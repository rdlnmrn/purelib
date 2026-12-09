module
import Purelib.Data.List.Append

public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Basic
public import Purelib.Computation.Query.Boundary

/-!
# Expanding integration model reads into their actual internal protocols

The finite stateful reader acquires each exact cached model once and appends
that same reply to the model log. The controller consumes its returned state;
pending bits and failures retain the original finite execution. The enclosing
protocol independently records the handler requests in execution order.
-/

public section

namespace Purelib.Integration.Program.Gaussian.CCL.Replay.Observation

open Purelib
open Purelib.CCL.Progressive
open Purelib.CCL.Progressive.IntegrationReplay
open Purelib.Data.CCL.Transducer
open Purelib.Integration.CertifiedProgram (Request)
open Purelib.Computation
open Purelib.Computation.Query
open Purelib.Data.List
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Process.Recipe (Cursor)
open Purelib.Data.Rat
open Purelib.Data.CCL.Encoding
open Purelib.Data.CCL.Transducer.Replay (Failure)

namespace Expansion

variable {Question : Type*} {Reply : Type*}

/-- Acquire one model and retain that actual reply after the preceding model exchanges. -/
private def reader (handlers : Nat → Protocol Question Reply CachedModel) (index : Nat) (before : Trace) :
    Protocol Question Reply (Except Empty (CachedModel × Trace)) :=
  (handlers index).map fun model => .ok (model, before ++ [⟨index, model⟩])

/-- Recover a successful value and model log from an acquisition route with no transport error. -/
private def execution {Value : Type} : Except Empty (Value × Trace) → Query.Basic.Execution Nat CachedModel Value
  | .error impossible => nomatch impossible
  | .ok (value, trace) => ⟨value, trace⟩

/-- One stateful read validates the same actual model and appends its complete exchange. -/
private theorem read_recorded {Error : Type*}
    (acquire : Nat → Trace → Protocol Question Reply (Except Error (CachedModel × Trace)))
    (inner : Nat → CachedModel) (outer : Question → Reply)
    (correct : ∀ index before, ((acquire index before).run outer).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]))
    (control : Control) (index : Nat) (before : Trace) :
    ((readUsing control acquire index before).run outer).value =
      .ok (((IntegrationReplay.read control index).run inner).value,
        before ++ ((IntegrationReplay.read control index).run inner).trace) := by
  unfold readUsing IntegrationReplay.read
  rw [Protocol.map_run_value, correct]
  rfl

/-- Recipe transport changes the same checked ball while preserving the acquired model log. -/
private theorem ball_recorded {Error : Type*}
    (acquire : Nat → Trace → Protocol Question Reply (Except Error (CachedModel × Trace)))
    (inner : Nat → CachedModel) (outer : Question → Reply)
    (correct : ∀ index before, ((acquire index before).run outer).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]))
    (control : Control) (recipe : Process.Recipe) (index : Nat) (before : Trace) :
    ((Process.Recipe.ballUsing control recipe acquire index before).run outer).value =
      .ok (((Process.Recipe.ball control recipe index).run inner).value,
        before ++ ((Process.Recipe.ball control recipe index).run
          inner).trace) := by
  unfold Process.Recipe.ballUsing Process.Recipe.ball
  rw [Protocol.map_run_value, read_recorded acquire inner outer correct,
    Protocol.map_run_value, Protocol.map_run_trace]
  rfl

/-- Cursor refinement retains its actual selected cursor, validation outcome and acquired exchanges. -/
private theorem observe_recorded {Error : Type*}
    (acquire : Nat → Trace → Protocol Question Reply (Except Error (CachedModel × Trace)))
    (inner : Nat → CachedModel) (outer : Question → Reply)
    (correct : ∀ index before, ((acquire index before).run outer).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]))
    (control : Control) (cursor : Cursor) (target : Fraction.Rational) (before : Trace) :
    ((Cursor.observeUsing control acquire cursor target before).run outer).value =
      .ok (((Cursor.observe control cursor target).run inner).value,
        before ++ ((Cursor.observe control cursor target).run inner).trace) := by
  unfold Cursor.observeUsing Cursor.observe
  rw [Protocol.map_run_value, ball_recorded acquire inner outer correct,
    Protocol.map_run_value, Protocol.map_run_trace]
  rfl

/-- The stateful controller retains the direct result and appends exactly its model exchanges. -/
private theorem step_recorded {Error : Type*}
    (acquire : Nat → Trace → Protocol Question Reply (Except Error (CachedModel × Trace)))
    (inner : Nat → CachedModel) (outer : Question → Reply)
    (correct : ∀ index before, ((acquire index before).run outer).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]))
    (control : Control) (mode : Replay.Mode) (before : Trace) :
    ((Controller.stepUsing control acquire mode before).run outer).value =
      .ok (((Controller.step control mode).run inner).value,
        before ++ ((Controller.step control mode).run inner).trace) := by
  cases mode with
  | initial cursor =>
      unfold Controller.stepUsing Controller.step Controller.initialStep
      rw [Protocol.map_run_value, observe_recorded acquire inner outer correct,
        Protocol.map_run_value, Protocol.map_run_trace]
      rfl
  | low count cursor =>
      unfold Controller.stepUsing Controller.step Controller.lowStep
      rw [Protocol.map_run_value, observe_recorded acquire inner outer correct,
        Protocol.map_run_value, Protocol.map_run_trace]
      rfl
  | loop kind count cursor domain =>
      unfold Controller.stepUsing Controller.step Controller.loopStep
      rw [Protocol.map_run_value, observe_recorded acquire inner outer correct,
        Protocol.map_run_value, Protocol.map_run_trace]
      rfl
  | residual cursor count upper =>
      unfold Controller.stepUsing Controller.step Controller.residualStep
      rw [Protocol.bind_run_value, observe_recorded acquire inner outer correct,
        Protocol.bind_run_value, Protocol.bind_run_trace]
      cases observed : ((Cursor.observe control cursor (Padding.Residual.paddingTarget (count + 1) / 6)).run
          inner).value with
      | error error =>
          simp only [-eq_self, -iff_self, Protocol.pure, Append.append_nil]
          rfl
      | ok value =>
          rcases value with ⟨next, ball⟩
          unfold Controller.residualAfter
          cases decision : Controller.residualDecision control count upper next ball with
          | inl emission =>
              simp only [-eq_self, -iff_self, decision, Protocol.pure, Append.append_nil]
              rfl
          | inr inverse =>
              rcases inverse with ⟨nextCursor, domain⟩
              simp only [-eq_self, -iff_self, decision]
              unfold Controller.loopStep
              rw [Protocol.map_run_value, observe_recorded acquire inner outer correct,
                Protocol.map_run_value, Protocol.map_run_trace]
              rw [Append.append_assoc]
              rfl

/-- A pending bit performs no acquisition; an empty queue retains the exact controller result. -/
private theorem next_recorded {Error : Type*}
    (acquire : Nat → Trace → Protocol Question Reply (Except Error (CachedModel × Trace)))
    (inner : Nat → CachedModel) (outer : Question → Reply)
    (correct : ∀ index before, ((acquire index before).run outer).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]))
    (control : Control) (machine : Replay.Machine) (before : Trace) :
    ((Machine.nextBitUsing control acquire machine before).run outer).value =
      .ok (((Machine.nextBit control machine).run inner).value,
        before ++ ((Machine.nextBit control machine).run inner).trace) := by
  unfold Machine.nextBitUsing Machine.nextBit
  cases machine.pending with
  | cons bit rest =>
      change Except.ok (_, before) = Except.ok (_, before ++ [])
      rw [Append.append_nil]
      rfl
  | nil =>
      rw [Protocol.map_run_value, step_recorded acquire inner outer correct,
        Protocol.map_run_value, Protocol.map_run_trace]
      rfl

/-- A checked step fixed at a failure adds no requests during the remaining finite iterations. -/
private theorem failed_iterations
    (step : Except Failure Replay.Machine → QueryComputation (Except Failure Replay.Machine))
    (error : Failure) (count : Nat) (inner : Nat → CachedModel)
    (fixed : (step (.error error)).run inner = ⟨.error error, []⟩) :
    (Protocol.iterate step count (.error error)).run inner = ⟨.error error, []⟩ := by
  induction count with
  | zero => rfl
  | succ count induction =>
      change ((step (.error error)).bind (Protocol.iterate step count)).run inner = _
      apply Query.Basic.Execution.ext
      · rw [Protocol.bind_run_value, fixed]
        exact congrArg Query.Basic.Execution.value induction
      · rw [Protocol.bind_run_trace, fixed]
        exact congrArg Query.Basic.Execution.trace induction

/-- Finite machine advancement threads the acquired log through every successful step and stopping failure. -/
private theorem advance_recorded {Error : Type*}
    (acquire : Nat → Trace → Protocol Question Reply (Except Error (CachedModel × Trace)))
    (inner : Nat → CachedModel) (outer : Question → Reply)
    (correct : ∀ index before, ((acquire index before).run outer).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]))
    (control : Control) (count : Nat) (machine : Replay.Machine) (before : Trace) :
    ((Machine.advanceUsing control acquire count machine before).run outer).value =
      .ok (((Machine.advance control machine count).run inner).value,
        before ++ ((Machine.advance control machine count).run inner).trace) := by
  induction count generalizing machine before with
  | zero =>
      change Except.ok (_, before) = Except.ok (_, before ++ [])
      rw [Append.append_nil]
      rfl
  | succ count induction =>
      rw [Machine.advanceUsing, Protocol.bind_run_value, next_recorded acquire inner outer correct]
      cases returned : ((Machine.nextBit control machine).run inner).value with
      | error error =>
          change Except.ok (Except.error error, _) = _
          unfold Machine.advance
          rw [Protocol.iterate, Protocol.bind_run_value, Protocol.bind_run_trace]
          dsimp only
          rw [returned]
          rw [failed_iterations]
          · rw [Append.append_nil]
          · rfl
      | ok next =>
          change ((Machine.advanceUsing control acquire count next _).run outer).value = _
          rw [induction]
          unfold Machine.advance
          rw [Protocol.iterate, Protocol.bind_run_value, Protocol.bind_run_trace]
          dsimp only
          rw [returned, Append.append_assoc]

/-- Expand finite machine advancement through the actual model handlers, retaining both ordered logs. -/
def advance (handlers : Nat → Protocol Question Reply CachedModel)
    (control : Control) (machine : Replay.Machine) (count : Nat) :
    Protocol Question Reply (Query.Basic.Execution Nat CachedModel (Except Failure Replay.Machine)) :=
  (Machine.advanceUsing control (reader handlers) count machine []).map execution

/-- Expanded finite advancement retains the complete direct machine execution with its actual cached replies. -/
theorem advance_value (handlers : Nat → Protocol Question Reply CachedModel)
    (control : Control) (machine : Replay.Machine) (count : Nat) (outer : Question → Reply) :
    ((advance handlers control machine count).run outer).value =
      (Machine.advance control machine count).run (fun i => ((handlers i).run outer).value) := by
  unfold advance
  rw [Protocol.map_run_value,
    advance_recorded (reader handlers) (fun i => ((handlers i).run outer).value) outer (fun _ _ => rfl)]
  rfl

/-- The selected reading and subsequent machine steps retain the complete direct observation execution. -/
private theorem observation_recorded {Error : Type*}
    (acquire : Nat → Trace → Protocol Question Reply (Except Error (CachedModel × Trace)))
    (inner : Nat → CachedModel) (outer : Question → Reply)
    (correct : ∀ index before, ((acquire index before).run outer).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]))
    (control : Control) (request : Request) (count : Nat) (before : Trace) :
    ((Basic.computationUsing control request count acquire before).run outer).value =
      .ok (((Basic.computation control request count).run inner).value,
        before ++ ((Basic.computation control request count).run inner).trace) := by
  unfold Basic.computationUsing Basic.computation requestReadingUsing requestReading
  rw [Protocol.bind_run_value, read_recorded acquire inner outer correct,
    Protocol.bind_run_value, Protocol.bind_run_trace]
  cases selected : ((IntegrationReplay.read control (selectedIndex control request)).run
      inner).value with
  | error error =>
      simp only [-eq_self, -iff_self, Basic.continueObservation, Protocol.pure, Append.append_nil]
      rfl
  | ok reading =>
      simp only [-eq_self, -iff_self, Basic.continueObservation]
      rw [Protocol.map_run_value, advance_recorded acquire inner outer correct,
        Protocol.map_run_value, Protocol.map_run_trace]
      rw [Append.append_assoc]
      rfl

/-- Expand each selected model read through its finite handler, retaining the complete original observation. -/
def computation (handlers : Nat → Protocol Question Reply CachedModel)
    (control : Control) (request : Request) (count : Nat) :
    Protocol Question Reply (Query.Basic.Execution Nat CachedModel (Except Failure Observation)) :=
  (Basic.computationUsing control request count (reader handlers) []).map execution

/-- Expanded execution retains the exact observation and every original cached-model reply in order. -/
theorem computation_value (handlers : Nat → Protocol Question Reply CachedModel)
    (control : Control) (request : Request) (count : Nat) (oracle : Question → Reply) :
    ((computation handlers control request count).run oracle).value =
      (Basic.computation control request count).run (fun index => ((handlers index).run oracle).value) := by
  unfold computation
  rw [Protocol.map_run_value,
    observation_recorded (reader handlers) (fun i => ((handlers i).run oracle).value) oracle (fun _ _ => rfl)]
  rfl

/-- Acquire one actual model, retaining the first typed acquisition error and every reached source request. -/
private def checkedReader {Error : Type*}
    (handlers : Nat → Protocol Question Reply (Except Error CachedModel)) (index : Nat) (before : Trace) :
    Protocol Question Reply (Except Error (CachedModel × Trace)) :=
  (handlers index).map (Except.map (fun model => (model, before ++ [⟨index, model⟩])))

/-- Expand finite model reads through checked handlers while retaining the original model execution and source trace. -/
def computationChecked {Error : Type*}
    (handlers : Nat → Protocol Question Reply (Except Error CachedModel))
    (control : Control) (request : Request) (count : Nat) :
    Protocol Question Reply (Except Error (Query.Basic.Execution Nat CachedModel (Except Failure Observation))) :=
  (Basic.computationUsing control request count (checkedReader handlers) []).map
    (Except.map (fun result => (⟨result.1, result.2⟩ : Query.Basic.Execution Nat CachedModel _)))

/-- Successful actual model handlers preserve the complete original observation and every ordered model exchange. -/
theorem computationChecked_value {Error : Type*}
    (handlers : Nat → Protocol Question Reply (Except Error CachedModel))
    (control : Control) (request : Request) (count : Nat) (oracle : Question → Reply)
    (inner : Nat → CachedModel)
    (correct : ∀ index, ((handlers index).run oracle).value = .ok (inner index)) :
    ((computationChecked handlers control request count).run oracle).value =
      .ok ((Basic.computation control request count).run inner) := by
  have readerCorrect : ∀ index before, ((checkedReader handlers index before).run oracle).value =
      .ok (inner index, before ++ [⟨index, inner index⟩]) := by
    intro index before
    unfold checkedReader
    rw [Protocol.map_run_value, correct]
    rfl
  unfold computationChecked
  rw [Protocol.map_run_value, observation_recorded (checkedReader handlers) inner oracle readerCorrect]
  rfl

/-- Exact source replay preserves the complete original model execution under the same successful handler contract. -/
theorem computationChecked_replay {Error : Type*}
    (handlers : Nat → Protocol Question Reply (Except Error CachedModel))
    (control : Control) (request : Request) (count : Nat) (oracle : Question → Reply)
    (inner : Nat → CachedModel)
    (correct : ∀ index, ((handlers index).run oracle).value = .ok (inner index)) :
    (computationChecked handlers control request count).replayExact
      ((computationChecked handlers control request count).run oracle).trace =
      .ok (.ok ((Basic.computation control request count).run inner)) :=
  ((computationChecked handlers control request count).replayExact_run oracle).trans
    (congrArg Except.ok (computationChecked_value handlers control request count oracle inner correct))

/-- Replay of the inner trace returns the original complete observation execution and outer model log. -/
theorem computation_replay (handlers : Nat → Protocol Question Reply CachedModel)
    (control : Control) (request : Request) (count : Nat) (oracle : Question → Reply) :
    (computation handlers control request count).replayExact
      ((computation handlers control request count).run oracle).trace =
      .ok ((Basic.computation control request count).run (fun index => ((handlers index).run oracle).value)) :=
  ((computation handlers control request count).replayExact_run oracle).trans
    (congrArg Except.ok (computation_value handlers control request count oracle))

/-- Outside-inner-trace payload changes preserve the observation and both complete ordered logs. -/
theorem payload_erasure {Payload : Type} [DecidableEq Question]
    (handlers : Nat → Protocol Question Reply CachedModel) (control : Control) (request : Request) (count : Nat)
    (oracle : Question → Reply) (payload : Payload) (outside : Payload → Question → Reply) :
    let computation := computation handlers control request count
    computation.run (Boundary.Trace.overlay (computation.run oracle).trace (outside payload)) =
      computation.run oracle :=
  Protocol.annotation_erasure (computation handlers control request count) oracle payload outside

end Expansion

end Purelib.Integration.Program.Gaussian.CCL.Replay.Observation
