module

public import Purelib.Integration.Exponential.Real.Paired.Frontier
public import Purelib.Integration.Exponential.Real.Observation.Progress
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat (AccuracyRequest)
/-!
# Paired observations through saved exponential integration

The finite real numerical traversal executes first and retains its complete
ordered execution. Its returned frontier is then observed with a retained
paired bank. A numerical stop retains the actual fresh or common stage;
a paired stop retains the returned frontier's completed and pending occurrences.
-/

public section

namespace Purelib.Integration.Exponential.Real.Paired.History

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Computation.Query
open Purelib.Integration.Exponential.Real.Observation
open Purelib.Integration.NumericalFrontier
open Purelib.Integration.NumericalFrontier.Continuous
open Purelib.Integration.NumericalFrontier.Continuous.Observation

/-- The complete finite numerical execution of a saved exponential integration request. -/
abbrev Execution (state : Real.integrationProcess.State) (request : AccuracyRequest) :=
  Basic.Execution (Continuation.Query (Progress.prepared state request))
    (Continuation.Reply (Progress.prepared state request) (Progress.bank state) request)
    Real.integrationProcess.State

set_option genInjectivity false in
/-- The returned numerical execution and paired progress on that exact frontier. -/
structure Result (state : Real.integrationProcess.State) (request : AccuracyRequest) where
  /-- The actual returned state and ordered original numerical question/reply occurrences. -/
  execution : Execution state request
  /-- The paired observations, saved states and pending work for the returned frontier. -/
  progress : Frontier.Progress execution.value.1

constructive_injectivity Result

/-- Continue the finite numerical history and pair its actual returned frontier.

A stopped numerical traversal returns its actual saved banks, completed prefix
and pending fresh or common work. A completed traversal retains its ordered
numerical replies; pairing retains the same frontier's saved observations,
typed failure and pending occurrences without repeating numerical requests. -/
@[expose] def observe (state : Real.integrationProcess.State) (request imaginary : AccuracyRequest)
    (bank : List Frontier.Saved) :
    Protocol Query Reply (Except (Progress.FiniteHistoryStop state request Failure) (Result state request)) :=
  (Progress.finiteHistoryWith (fun question => (Protocol.query question).map Except.ok) id state request).bind
    fun result => match result with
    | .error stopped => .pure (.error stopped)
    | .ok execution => (Frontier.observeFrontier execution.value.1 imaginary bank).map fun progress =>
        .ok ⟨execution, progress⟩

/-- Exact replay returns the same stopped numerical work or completed paired progress. -/
theorem replay (state : Real.integrationProcess.State) (request imaginary : AccuracyRequest)
    (bank : List Frontier.Saved) (oracle : Query → Reply) :
    let protocol := observe state request imaginary bank
    protocol.replayExact (protocol.run oracle).trace = .ok (protocol.run oracle).value :=
  (observe state request imaginary bank).replayExact_run oracle

/-- Original tagged replies return the requested numerical state, its ordered replies and a completed paired frontier.

The numerical trace follows the actual fresh mesh and common refinement with
their original cached banks. Pairing completes every returned frontier occurrence
in order and meets the imaginary request at each retained paired point. -/
theorem observe_original_finished (state : Real.integrationProcess.State) (request imaginary : AccuracyRequest)
    (bank : List Frontier.Saved) :
    ∃ (execution : Execution state request) (progress : Frontier.Progress execution.value.1),
      ((observe state request imaginary bank).run original).value = .ok ⟨execution, progress⟩ ∧
      execution.value = Real.integrationProcess.request state request.tolerance request.positive ∧
      Progress.OriginalHistoryTrace (fun question => (Protocol.query question).map Except.ok) id
        state request original execution.trace ∧
      progress.pending = [] ∧ progress.failure = none ∧
      progress.completed.map (fun entry => entry.occurrence) = Frontier.occurrences execution.value.1 ∧
      (∀ entry ∈ progress.completed, entry.state.paired.imaginary.interval.width < imaginary.tolerance) := by
  obtain ⟨execution, returned, value, trace⟩ := Progress.finiteHistoryWith_original_trace
    (fun question => (Protocol.query question).map Except.ok) id state request original (fun _ => rfl)
  let progress := ((Frontier.observeFrontier execution.value.1 imaginary bank).run original).value
  have finished := Frontier.observeFrontier_original_finished execution.value.1 imaginary bank
  have ordered := Frontier.observeFrontier_original_order execution.value.1 imaginary bank
  have accurate := Frontier.observeFrontier_original_accurate execution.value.1 imaginary bank
  refine ⟨execution, progress, ?_, value, trace, finished.1, finished.2, ordered, accurate⟩
  unfold observe
  rw [Protocol.bind_run_value, returned, Protocol.map_run_value]

end Purelib.Integration.Exponential.Real.Paired.History

end
