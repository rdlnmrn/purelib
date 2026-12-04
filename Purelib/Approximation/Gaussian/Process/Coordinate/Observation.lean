module
public import Purelib.Approximation.Gaussian.Process.Coordinate
public import Purelib.Computation.Query.Boundary
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing paired Gaussian coordinate requests

The original Gaussian process and retained state are fixed inputs. The
displayed requests are the actual state refinements and ball readbacks; each
returned state and ball is consumed directly by the coordinate construction.
Replay requires decidable equality of the original finite state type.
-/

public section

namespace Purelib.Approximation.Gaussian.Process.Coordinate.Observation

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Enclosure
open Purelib.Computation.Query
open Purelib.Data.Gaussian
open Purelib.Data.Rat

set_option genInjectivity false in
/-- One actual Gaussian state refinement or ball readback. -/
inductive Request (State : Type) where
  /-- Refine the displayed original state to a positive squared target. -/ | refine
      (previous : State) (target : Fraction.Rational) (positive : 0 < target)
  /-- Read the original Gaussian ball at the displayed state. -/ | ball (state : State)
  deriving @[expose] DecidableEq

constructive_injectivity Request

/-- A returned state or ball certified against the exact original process request. -/
@[expose] def Response (process : Process) : Request process.State → Type
  | .refine previous target positive => {next : process.State // next = process.refine previous target positive}
  | .ball state => {ball : Ball // ball = process.ball state}

/-- An original request paired with its certified state or ball reply. -/
abbrev Reply (process : Process) := Σ request : Request process.State, Response process request

set_option genInjectivity false in
/-- A reply to a different original Gaussian process request. -/
structure Invalid (State : Type) where
  /-- The request actually made by the paired construction. -/ requested : Request State
  /-- The request identified by the returned reply. -/ reported : Request State
  /-- The returned reply does not belong to the requested operation. -/ different : reported ≠ requested

constructive_injectivity Invalid

/-- Execute one original Gaussian process request and retain its exact reply. -/
@[expose] def original (process : Process) : (request : Request process.State) → Reply process
  | .refine previous target positive =>
      ⟨.refine previous target positive, ⟨process.refine previous target positive, rfl⟩⟩
  | .ball state => ⟨.ball state, ⟨process.ball state, rfl⟩⟩

/-- The original process reply identifies exactly the request that produced it. -/
theorem original_request (process : Process) (request : Request process.State) :
    (original process request).1 = request := by
  cases request <;> rfl

/-- A coordinate state certified as the complete original request from its retained predecessor. -/
abbrev CertifiedState {process : Process} {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :=
  {next : State process origin read // next = State.request coordinateSq previous tolerance positive}

/-- The exact squared-error request associated with a coordinate tolerance. -/
@[expose] def refinementRequest {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational}
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    Request process.State :=
  .refine previous.current ((tolerance / 4) ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct (Bounds.Quarter.quarter_pos positive) 2)

/-- The original process state returned by a coordinate's squared-error request. -/
abbrev ReturnedState {process : Process} {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :=
  Response process (refinementRequest previous tolerance positive)

/-- Assemble a coordinate from the already returned original process state and ball. -/
@[expose] def assembleState {process : Process} {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (ball : Response process (.ball next.val)) :
    CertifiedState coordinateSq previous tolerance positive :=
  ⟨State.requestWith coordinateSq previous tolerance positive next.val next.property ball.val ball.property,
    State.requestWith_eq coordinateSq previous tolerance positive next.val next.property ball.val ball.property⟩

set_option genInjectivity false in
/-- A failed coordinate request retains a successful refinement when its ball readback fails. -/
inductive CoordinateFailure {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational}
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (Error : Type) where
  /-- The original refinement did not produce a valid response. -/
  | refinement (reason : Error)
  /-- The exact returned refinement was saved before its ball response failed. -/
  | ball (next : ReturnedState previous tolerance positive) (reason : Error)

constructive_injectivity CoordinateFailure

/-- Finish the ball branch using the retained refinement and its actual readback result. -/
@[expose] def finishBall {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Error : Type}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive)
    (observed : Except Error (Response process (.ball next.val))) :
    Except (CoordinateFailure previous tolerance positive Error)
      (CertifiedState coordinateSq previous tolerance positive) :=
  match observed with
  | .error invalid => .error (.ball next invalid)
  | .ok ball => .ok (assembleState coordinateSq previous tolerance positive next ball)

/-- Check one original request directly in the finite protocol constructors.

The exact returned request decides whether its dependent response is transported
or an invalid-request witness is returned. -/
@[expose] def checkedProtocol (process : Process) [DecidableEq process.State]
    (request : Request process.State) :
    Protocol (Request process.State) (Reply process) (Except (Invalid process.State) (Response process request)) :=
  (Protocol.query request).bind fun reply =>
    if same : reply.1 = request then Protocol.pure (.ok (same ▸ reply.2))
    else Protocol.pure (.error ⟨request, reply.1, same⟩)

/-- Perform a coordinate request using two sequential finite protocol operations.

The second operation is selected only after a successful refinement and uses
that exact returned state; a failed ball readback retains it in the failure. -/
@[expose] def coordinateWithProtocol {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    Protocol Question Reply
      (Except (CoordinateFailure previous tolerance positive Error)
        (CertifiedState coordinateSq previous tolerance positive)) :=
  (ask (refinementRequest previous tolerance positive)).bind fun refined =>
    match refined with
    | .error invalid => Protocol.pure (.error (.refinement invalid))
    | .ok next => (ask (.ball next.val)).map (finishBall coordinateSq previous tolerance positive next)

/-- Original supplied operation replies reconstruct the exact original coordinate state.

The premise concerns the actual supplied handler executions. It does not
construct a handler or replace its returned refinement and ball data. -/
theorem coordinateWithProtocol_original {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (oracle : Question → Reply)
    (answers : ∀ operation, ((ask operation).run oracle).value =
      .ok (original_request process operation ▸ (original process operation).2)) :
    ((coordinateWithProtocol ask coordinateSq previous tolerance positive).run oracle).value =
      .ok ⟨State.request coordinateSq previous tolerance positive, rfl⟩ := by
  unfold coordinateWithProtocol
  rw [Protocol.bind_run_value, answers]
  dsimp only [original, original_request]
  rw [Protocol.map_run_value, answers]
  apply congrArg Except.ok
  apply Subtype.ext
  rfl

/-- Equal actual finite operation executions preserve the complete coordinate execution.

The equality retains returned states, staged failures and ordered replies,
including the returned refinement used to select the ball request. -/
theorem coordinateWithProtocol_run_eq {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (first second : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (oracle : Question → Reply)
    (same : ∀ operation, (first operation).run oracle = (second operation).run oracle) :
    (coordinateWithProtocol first coordinateSq previous tolerance positive).run oracle =
      (coordinateWithProtocol second coordinateSq previous tolerance positive).run oracle := by
  unfold coordinateWithProtocol
  apply Protocol.bind_execution_eq _ _ _ _ oracle
    (same (refinementRequest previous tolerance positive))
  cases ((second (refinementRequest previous tolerance positive)).run oracle).value with
  | error invalid => rfl
  | ok next =>
      exact Protocol.map_execution_eq _ _ _ oracle (same (.ball next.val))

/-- Complete a retained refinement using one finite ball-readback protocol. -/
@[expose] def resumeWithProtocol {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) :
    Protocol Question Reply
      (Except (CoordinateFailure previous tolerance positive Error)
        (CertifiedState coordinateSq previous tolerance positive)) :=
  (ask (.ball next.val)).map (finishBall coordinateSq previous tolerance positive next)

/-- Observe one coordinate through direct finite checked protocols.

At most one refinement and one subsequent ball readback are requested. -/
@[expose] def coordinateProtocol {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    Protocol (Request process.State) (Reply process)
      (Except (Invalid process.State) (CertifiedState coordinateSq previous tolerance positive)) :=
  (coordinateWithProtocol (checkedProtocol process) coordinateSq previous tolerance positive).map fun result =>
    match result with
    | .error (.refinement invalid) => .error invalid
    | .error (.ball _ invalid) => .error invalid
    | .ok next => .ok next

/-- A checked protocol transports a matching reply and identifies a mismatched request. -/
theorem checkedProtocol_value (process : Process) [DecidableEq process.State]
    (request : Request process.State) (oracle : Request process.State → Reply process) :
    ((checkedProtocol process request).run oracle).value =
      if same : (oracle request).1 = request then .ok (same ▸ (oracle request).2)
      else .error ⟨request, (oracle request).1, same⟩ := by
  unfold checkedProtocol
  rw [Protocol.bind_run_value]
  change ((if same : (oracle request).1 = request then
    Protocol.pure (Except.ok (same ▸ (oracle request).2))
    else Protocol.pure (Except.error
      (⟨request, (oracle request).1, same⟩ : Invalid process.State))).run oracle).value = _
  by_cases same : (oracle request).1 = request
  · rw [dite_eq_left same, dite_eq_left same]
    rfl
  · rw [dite_eq_right same, dite_eq_right same]
    rfl

/-- A checked protocol records exactly the request and the reply actually returned. -/
theorem checkedProtocol_trace (process : Process) [DecidableEq process.State]
    (request : Request process.State) (oracle : Request process.State → Reply process) :
    ((checkedProtocol process request).run oracle).trace = [⟨request, oracle request⟩] := by
  unfold checkedProtocol
  rw [Protocol.bind_run_trace]
  change [⟨request, oracle request⟩] ++ ((if same : (oracle request).1 = request then
    Protocol.pure (Except.ok (same ▸ (oracle request).2))
    else Protocol.pure (Except.error
      (⟨request, (oracle request).1, same⟩ : Invalid process.State))).run oracle).trace = _
  by_cases same : (oracle request).1 = request
  · rw [dite_eq_left same]
    rfl
  · rw [dite_eq_right same]
    rfl

/-- An original checked reply returns its certified response. -/
theorem checkedProtocol_original (process : Process) [DecidableEq process.State]
    (request : Request process.State) :
    ((checkedProtocol process request).run (original process)).value =
      .ok (original_request process request ▸ (original process request).2) := by
  rw [checkedProtocol_value, dite_eq_left (original_request process request)]

/-- Exact replay of a checked run preserves its value and consumes its recorded request. -/
theorem checkedProtocol_replay (process : Process) [DecidableEq process.State]
    (request : Request process.State) (oracle : Request process.State → Reply process) :
    (checkedProtocol process request).replayExact [⟨request, oracle request⟩] =
      .ok ((checkedProtocol process request).run oracle).value := by
  rw [← checkedProtocol_trace process request oracle]
  exact (checkedProtocol process request).replayExact_run oracle

/-- A coordinate protocol returns the actual first failure or the assembled returned state.

A successful refinement selects the ball request using that exact returned state;
its result is consumed by the same assembly operation as the original request. -/
theorem coordinateProtocol_value {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (oracle : Request process.State → Reply process) :
    ((coordinateProtocol coordinateSq previous tolerance positive).run oracle).value =
      match ((checkedProtocol process (refinementRequest previous tolerance positive)).run oracle).value with
      | .error invalid => .error invalid
      | .ok next => (((checkedProtocol process (.ball next.val)).run oracle).value).map
          (assembleState coordinateSq previous tolerance positive next) := by
  unfold coordinateProtocol coordinateWithProtocol
  rw [Protocol.map_run_value, Protocol.bind_run_value]
  cases ((checkedProtocol process (refinementRequest previous tolerance positive)).run oracle).value with
  | error invalid => rfl
  | ok next =>
      rw [Protocol.map_run_value]
      cases observed : ((checkedProtocol process (.ball next.val)).run oracle).value with
      | error invalid =>
          change .error invalid =
            (((checkedProtocol process (.ball next.val)).run oracle).value).map
              (assembleState coordinateSq previous tolerance positive next)
          exact congrArg (Except.map (assembleState coordinateSq previous tolerance positive next)) observed.symm
      | ok ball =>
          change .ok (assembleState coordinateSq previous tolerance positive next ball) =
            (((checkedProtocol process (.ball next.val)).run oracle).value).map
              (assembleState coordinateSq previous tolerance positive next)
          exact congrArg (Except.map (assembleState coordinateSq previous tolerance positive next)) observed.symm

/-- A coordinate protocol records the refinement and, if it succeeds, the selected ball readback in order. -/
theorem coordinateProtocol_trace {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (oracle : Request process.State → Reply process) :
    ((coordinateProtocol coordinateSq previous tolerance positive).run oracle).trace =
      ((checkedProtocol process (refinementRequest previous tolerance positive)).run oracle).trace ++
        match ((checkedProtocol process (refinementRequest previous tolerance positive)).run oracle).value with
        | .error _ => []
        | .ok next => ((checkedProtocol process (.ball next.val)).run oracle).trace := by
  unfold coordinateProtocol coordinateWithProtocol
  rw [Protocol.map_run_trace, Protocol.bind_run_trace]
  cases ((checkedProtocol process (refinementRequest previous tolerance positive)).run oracle).value with
  | error invalid => rfl
  | ok next => rw [Protocol.map_run_trace]

/-- Original replies reconstruct the complete coordinate from the original predecessor. -/
theorem coordinateProtocol_original {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    ((coordinateProtocol coordinateSq previous tolerance positive).run (original process)).value =
      .ok ⟨State.request coordinateSq previous tolerance positive, rfl⟩ := by
  unfold coordinateProtocol coordinateWithProtocol
  rw [Protocol.map_run_value, Protocol.bind_run_value, checkedProtocol_original]
  dsimp only [original, original_request]
  rw [Protocol.map_run_value, checkedProtocol_original]
  apply congrArg Except.ok
  apply Subtype.ext
  rfl

/-- Original execution records exactly the refinement followed by its returned state's ball. -/
theorem coordinateProtocol_original_trace {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    ((coordinateProtocol coordinateSq previous tolerance positive).run (original process)).trace =
      [⟨refinementRequest previous tolerance positive,
          original process (refinementRequest previous tolerance positive)⟩,
        ⟨.ball (State.request coordinateSq previous tolerance positive).current,
          original process (.ball (State.request coordinateSq previous tolerance positive).current)⟩] := by
  rw [coordinateProtocol_trace, checkedProtocol_original, checkedProtocol_trace]
  dsimp only [original, original_request]
  rw [checkedProtocol_trace]
  rfl

/-- Exact replay recovers the original coordinate without reissuing either request. -/
theorem coordinateProtocol_replay {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    let protocol := coordinateProtocol coordinateSq previous tolerance positive
    protocol.replayExact (protocol.run (original process)).trace =
      .ok (.ok ⟨State.request coordinateSq previous tolerance positive, rfl⟩) := by
  dsimp only
  rw [Protocol.replayExact_run, coordinateProtocol_original]

/-- The original coordinate execution issues exactly two requests. -/
theorem coordinateProtocol_original_count {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    ((coordinateProtocol coordinateSq previous tolerance positive).run (original process)).trace.length = 2 := by
  rw [coordinateProtocol_original_trace]
  rfl

/-- A recorded coordinate run replays its complete result for any replies, including failures. -/
theorem coordinateProtocol_replay_run {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (oracle : Request process.State → Reply process) :
    let protocol := coordinateProtocol coordinateSq previous tolerance positive
    protocol.replayExact (protocol.run oracle).trace = .ok (protocol.run oracle).value :=
  (coordinateProtocol coordinateSq previous tolerance positive).replayExact_run oracle

/-- A ball failure after successful refinement retains the very state used for the readback. -/
theorem coordinateWithProtocol_ball_failure {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (oracle : Question → Reply) (reason : Error)
    (refined : ((ask (refinementRequest previous tolerance positive)).run oracle).value = .ok next)
    (failure : ((ask (.ball next.val)).run oracle).value = .error reason) :
    ((coordinateWithProtocol ask coordinateSq previous tolerance positive).run oracle).value =
      .error (.ball next reason) := by
  unfold coordinateWithProtocol
  rw [Protocol.bind_run_value, refined, Protocol.map_run_value, failure]
  rfl

/-- A failed refinement ends the coordinate protocol with the same reason. -/
theorem coordinateWithProtocol_refinement_failure {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (oracle : Question → Reply) (reason : Error)
    (failure : ((ask (refinementRequest previous tolerance positive)).run oracle).value = .error reason) :
    ((coordinateWithProtocol ask coordinateSq previous tolerance positive).run oracle).value =
      .error (.refinement reason) := by
  unfold coordinateWithProtocol
  rw [Protocol.bind_run_value, failure]
  rfl

/-- The resumed protocol consumes only the ball observation of the retained refinement. -/
theorem resumeWithProtocol_value {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (oracle : Question → Reply) :
    ((resumeWithProtocol ask coordinateSq previous tolerance positive next).run oracle).value =
      finishBall coordinateSq previous tolerance positive next ((ask (.ball next.val)).run oracle).value := by
  exact Protocol.map_run_value _ _ _

/-- The resumed protocol preserves the ordered trace of its single ball-readback operation. -/
theorem resumeWithProtocol_trace {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (oracle : Question → Reply) :
    ((resumeWithProtocol ask coordinateSq previous tolerance positive next).run oracle).trace =
      ((ask (.ball next.val)).run oracle).trace := by
  exact Protocol.map_run_trace _ _ _

/-- An original ball reply completes the retained refinement as the exact coordinate state. -/
theorem resumeWithProtocol_original {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (oracle : Question → Reply)
    (answer : ((ask (.ball next.val)).run oracle).value =
      .ok (original_request process (.ball next.val) ▸ (original process (.ball next.val)).2)) :
    ((resumeWithProtocol ask coordinateSq previous tolerance positive next).run oracle).value =
      .ok ⟨State.request coordinateSq previous tolerance positive, rfl⟩ := by
  rw [resumeWithProtocol_value, answer]
  apply congrArg Except.ok
  apply Subtype.ext
  exact (assembleState coordinateSq previous tolerance positive next _).property

/-- A failed resumed ball readback retains the original successful refinement and failure reason. -/
theorem resumeWithProtocol_failure {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (oracle : Question → Reply) (reason : Error)
    (failure : ((ask (.ball next.val)).run oracle).value = .error reason) :
    ((resumeWithProtocol ask coordinateSq previous tolerance positive next).run oracle).value =
      .error (.ball next reason) := by
  rw [resumeWithProtocol_value, failure]
  rfl

/-- Exact replay recovers the resumed value, including any retained refinement on failure. -/
theorem resumeWithProtocol_replay {process : Process} {origin : process.State}
    {read : Basic.Canonical → Fraction.Rational} {Question Reply Error : Type}
    (ask : (operation : Request process.State) →
      Protocol Question Reply (Except Error (Response process operation)))
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (oracle : Question → Reply) :
    let protocol := resumeWithProtocol ask coordinateSq previous tolerance positive next
    protocol.replayExact (protocol.run oracle).trace = .ok (protocol.run oracle).value :=
  (resumeWithProtocol ask coordinateSq previous tolerance positive next).replayExact_run oracle

/-- Resuming with the checked protocol makes exactly the retained state's ball request. -/
theorem resumeWithProtocol_checked_trace {process : Process} [DecidableEq process.State]
    {origin : process.State} {read : Basic.Canonical → Fraction.Rational}
    (coordinateSq : ∀ value center, (read value - read center) ^ 2 ≤ Norm.Basic.normSq (value - center))
    (previous : State process origin read) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (next : ReturnedState previous tolerance positive) (oracle : Request process.State → Reply process) :
    ((resumeWithProtocol (checkedProtocol process) coordinateSq previous tolerance positive next).run oracle).trace =
      [⟨.ball next.val, oracle (.ball next.val)⟩] := by
  rw [resumeWithProtocol_trace, checkedProtocol_trace]

/-- A paired state certified as the original construction from its retained real coordinate. -/
abbrev CertifiedFromReal {process : Process} {origin : process.State}
    (real : State process origin Basic.Canonical.re) :=
  {paired : Paired process origin // paired = Paired.fromReal real}

/-- Construct the original paired state from the supplied original origin-ball reply. -/
@[expose] def assembleFromReal {process : Process} {origin : process.State}
    (real : State process origin Basic.Canonical.re) (observed : Response process (.ball origin)) :
    CertifiedFromReal real :=
  ⟨Paired.fromRealWith real observed.val observed.property, Paired.fromRealWith_eq real observed.val observed.property⟩

/-- A retained original origin-ball reply and the pair constructed from that same reply. -/
abbrev CachedFromReal {process : Process} {origin : process.State}
    (real : State process origin Basic.Canonical.re) :=
  Σ observed : Response process (.ball origin),
    {paired : Paired process origin // paired = Paired.fromRealWith real observed.val observed.property}

/-- Assemble the retained origin ball and the pair that consumes it. -/
@[expose] def assembleCachedFromReal {process : Process} {origin : process.State}
    (real : State process origin Basic.Canonical.re) (observed : Response process (.ball origin)) :
    CachedFromReal real :=
  ⟨observed, ⟨Paired.fromRealWith real observed.val observed.property, rfl⟩⟩

/-- Observe the origin ball once and consume its certified original reply. -/
@[expose] def observeOrigin {process : Process} [DecidableEq process.State] {origin : process.State}
    {Result : Type} (consume : Response process (.ball origin) → Result) :
    Protocol (Request process.State) (Reply process) (Except (Invalid process.State) Result) :=
  (checkedProtocol process (.ball origin)).map fun result => result.map consume

/-- Observe and retain the origin ball together with the pair constructed from that exact reply. -/
@[expose] def fromRealCached {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) :
    Protocol (Request process.State) (Reply process) (Except (Invalid process.State) (CachedFromReal real)) :=
  observeOrigin (assembleCachedFromReal real)

/-- Observe the original origin ball once when attaching the imaginary coordinate to a real state. -/
@[expose] def fromReal {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) :
    Protocol (Request process.State) (Reply process) (Except (Invalid process.State) (CertifiedFromReal real)) :=
  observeOrigin (assembleFromReal real)

/-- Original execution retains the exact origin ball and its paired construction. -/
theorem fromRealCached_original {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) :
    ((fromRealCached real).run (original process)).value =
      .ok ⟨⟨process.ball origin, rfl⟩, ⟨Paired.fromReal real, rfl⟩⟩ := by
  unfold fromRealCached observeOrigin
  rw [Protocol.map_run_value, checkedProtocol_original]
  rfl

/-- The retained origin ball is obtained by exactly one original process request. -/
theorem fromRealCached_trace {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) (oracle : Request process.State → Reply process) :
    ((fromRealCached real).run oracle).trace = [⟨.ball origin, oracle (.ball origin)⟩] := by
  unfold fromRealCached observeOrigin
  rw [Protocol.map_run_trace, checkedProtocol_trace]

/-- Exact replay retains the original origin ball without another readback. -/
theorem fromRealCached_replay {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) :
    (fromRealCached real).replayExact ((fromRealCached real).run (original process)).trace =
      .ok (.ok ⟨⟨process.ball origin, rfl⟩, ⟨Paired.fromReal real, rfl⟩⟩) := by
  rw [(fromRealCached real).replayExact_run, fromRealCached_original]

/-- Original execution returns the exact paired state attached to the retained real coordinate. -/
theorem fromReal_original {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) :
    ((fromReal real).run (original process)).value = .ok ⟨Paired.fromReal real, rfl⟩ := by
  unfold fromReal observeOrigin
  rw [Protocol.map_run_value, checkedProtocol_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact (assembleFromReal real _).property

/-- The origin-ball observer retains its single actual request for every supplied reply function. -/
theorem fromReal_trace {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) (oracle : Request process.State → Reply process) :
    ((fromReal real).run oracle).trace = [⟨.ball origin, oracle (.ball origin)⟩] := by
  unfold fromReal observeOrigin
  rw [Protocol.map_run_trace, checkedProtocol_trace]

/-- A reply to another operation is reported and no later Gaussian operation is attempted. -/
theorem fromReal_invalid {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) (oracle : Request process.State → Reply process)
    (different : (oracle (.ball origin)).1 ≠ .ball origin) :
    ((fromReal real).run oracle).value =
      .error ⟨.ball origin, (oracle (.ball origin)).1, different⟩ := by
  unfold fromReal observeOrigin
  rw [Protocol.map_run_value, checkedProtocol_value, dite_eq_right different]
  rfl

/-- Exact replay reconstructs the paired state without another origin-ball readback. -/
theorem fromReal_replay {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) :
    let program := fromReal real
    program.replayExact (program.run (original process)).trace =
      .ok (.ok ⟨Paired.fromReal real, rfl⟩) := by
  let program := fromReal real
  change program.replayExact (program.run (original process)).trace = _
  rw [program.replayExact_run, fromReal_original]

/-- Replies outside the displayed origin-ball request preserve the complete result and trace. -/
theorem fromReal_payload_erasure {process : Process} [DecidableEq process.State] {origin : process.State}
    (real : State process origin Basic.Canonical.re) {Payload : Type} (payload : Payload)
    (outside : Payload → Request process.State → Reply process) :
    let program := fromReal real
    program.run (Boundary.Trace.overlay (program.run (original process)).trace (outside payload)) =
      program.run (original process) :=
  (fromReal real).annotation_erasure (original process) payload outside

/-- Every possible reading of the returned real request remains possible at the prior shared state. -/
theorem realPrevious {process : Process} {origin : process.State} (paired : Paired process origin)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (real : CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq paired.realBase tolerance positive) :
    ∀ {value}, process.Possible real.val.current value → process.Possible paired.current value := by
  intro value possible
  have state_eq := congrArg (fun state : State process origin Basic.Canonical.re => state.current) real.property
  change real.val.current = process.refine paired.current ((tolerance / 4) ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct (Bounds.Quarter.quarter_pos positive) 2) at state_eq
  rw [state_eq] at possible
  exact process.refine_persists paired.current _ _ possible

/-- Every possible reading of the returned imaginary request remains possible at its actual real predecessor. -/
theorem imaginaryPrevious {process : Process} {origin : process.State} (paired : Paired process origin)
    (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (real : CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq paired.realBase realTolerance realPositive)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance)
    (imaginary : CertifiedState Norm.Coordinates.im_sub_sq_le_basic_normSq
      (paired.imaginaryBase real.val (realPrevious paired realTolerance realPositive real))
      imaginaryTolerance imaginaryPositive) :
    ∀ {value}, process.Possible imaginary.val.current value → process.Possible real.val.current value := by
  intro value possible
  have state_eq := congrArg (fun state : State process origin Basic.Canonical.im => state.current) imaginary.property
  change imaginary.val.current = process.refine real.val.current ((imaginaryTolerance / 4) ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct (Bounds.Quarter.quarter_pos imaginaryPositive) 2) at state_eq
  rw [state_eq] at possible
  exact process.refine_persists real.val.current _ _ possible

/-- A returned imaginary-only state remains possible at the original shared Gaussian state. -/
theorem imaginaryOnlyPrevious {process : Process} {origin : process.State} (paired : Paired process origin)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (imaginary : CertifiedState Norm.Coordinates.im_sub_sq_le_basic_normSq paired.imaginaryAtCurrent
      tolerance positive) :
    ∀ {value}, process.Possible imaginary.val.current value → process.Possible paired.current value := by
  intro value possible
  have state_eq := congrArg (fun state : State process origin Basic.Canonical.im => state.current) imaginary.property
  change imaginary.val.current = process.refine paired.current ((tolerance / 4) ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct (Bounds.Quarter.quarter_pos positive) 2) at state_eq
  rw [state_eq] at possible
  exact process.refine_persists paired.current _ _ possible

/-- A paired state certified as the original imaginary-only request. -/
abbrev CertifiedImaginary {process : Process} {origin : process.State} (paired : Paired process origin)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) :=
  {next : Paired process origin // next = paired.requestImaginary tolerance positive}

/-- Attach the returned imaginary state while retaining the exact original real coordinate. -/
@[expose] def assembleImaginary {process : Process} {origin : process.State} (paired : Paired process origin)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (imaginary : CertifiedState Norm.Coordinates.im_sub_sq_le_basic_normSq paired.imaginaryAtCurrent
      tolerance positive) : CertifiedImaginary paired tolerance positive := by
  let result := paired.withImaginary imaginary.val (imaginaryOnlyPrevious paired tolerance positive imaginary)
  have same : result = paired.requestImaginary tolerance positive := by
    cases imaginary with
    | mk imaginary imaginary_eq =>
      cases imaginary_eq
      rfl
  exact ⟨result, same⟩

/-- Observe only the imaginary refinement and ball readback from the retained shared state. -/
@[expose] def imaginaryOnly {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    Protocol (Request process.State) (Reply process)
      (Except (Invalid process.State) (CertifiedImaginary saved tolerance positive)) :=
  (coordinateProtocol Norm.Coordinates.im_sub_sq_le_basic_normSq saved.imaginaryAtCurrent tolerance positive).map
    (fun result => result.map (assembleImaginary saved tolerance positive))

/-- Original execution retains the exact real state and the original imaginary-only result. -/
theorem imaginaryOnly_original {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    ((imaginaryOnly saved tolerance positive).run (original process)).value =
      .ok ⟨saved.requestImaginary tolerance positive, rfl⟩ := by
  unfold imaginaryOnly
  rw [Protocol.map_run_value, coordinateProtocol_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact (assembleImaginary saved tolerance positive _).property

/-- The imaginary-only observer records exactly one refinement and its actual ball readback. -/
theorem imaginaryOnly_trace {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    ((imaginaryOnly saved tolerance positive).run (original process)).trace =
      [⟨refinementRequest saved.imaginaryAtCurrent tolerance positive,
          original process (refinementRequest saved.imaginaryAtCurrent tolerance positive)⟩,
        ⟨.ball (saved.requestImaginary tolerance positive).current,
          original process (.ball (saved.requestImaginary tolerance positive).current)⟩] := by
  unfold imaginaryOnly
  rw [Protocol.map_run_trace, coordinateProtocol_original_trace]
  rfl

/-- Exact replay recovers the same imaginary-only result without repeating either original process call. -/
theorem imaginaryOnly_replay {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    let program := imaginaryOnly saved tolerance positive
    program.replayExact (program.run (original process)).trace =
      .ok (.ok ⟨saved.requestImaginary tolerance positive, rfl⟩) := by
  let program := imaginaryOnly saved tolerance positive
  change program.replayExact (program.run (original process)).trace = _
  rw [program.replayExact_run, imaginaryOnly_original]

/-- Replies outside the displayed imaginary-only requests preserve the complete result and ordered trace. -/
theorem imaginaryOnly_payload_erasure {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    {Payload : Type} (payload : Payload) (outside : Payload → Request process.State → Reply process) :
    let program := imaginaryOnly saved tolerance positive
    program.run (Boundary.Trace.overlay (program.run (original process)).trace (outside payload)) =
      program.run (original process) :=
  (imaginaryOnly saved tolerance positive).annotation_erasure (original process) payload outside

/-- A paired state certified as the exact request from its original shared Gaussian predecessor. -/
abbrev CertifiedPaired {process : Process} {origin : process.State} (paired : Paired process origin)
    (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :=
  {next : Paired process origin //
    next = paired.request realTolerance realPositive imaginaryTolerance imaginaryPositive}

/-- Assemble the paired result from the two actual returned coordinate states. -/
@[expose] def assemblePaired {process : Process} {origin : process.State} (paired : Paired process origin)
    (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (real : CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq paired.realBase realTolerance realPositive)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance)
    (imaginary : CertifiedState Norm.Coordinates.im_sub_sq_le_basic_normSq
      (paired.imaginaryBase real.val (realPrevious paired realTolerance realPositive real))
      imaginaryTolerance imaginaryPositive) :
    CertifiedPaired paired realTolerance realPositive imaginaryTolerance imaginaryPositive := by
  let result : Paired process origin :=
    { real := real.val
      imaginary := imaginary.val
      current := imaginary.val.current
      real_persists := imaginaryPrevious paired realTolerance realPositive real imaginaryTolerance imaginaryPositive
        imaginary
      imaginary_persists := fun possible => possible }
  have same : result = paired.request realTolerance realPositive imaginaryTolerance imaginaryPositive := by
    cases real with
    | mk real real_eq =>
      cases real_eq
      cases imaginary with
      | mk imaginary imaginary_eq =>
        cases imaginary_eq
        rfl
  exact ⟨result, same⟩

/-- Observe the actual paired Gaussian request, using the returned real state as the imaginary predecessor. -/
@[expose] def paired {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :
    Protocol (Request process.State) (Reply process)
      (Except (Invalid process.State) (CertifiedPaired saved realTolerance realPositive imaginaryTolerance
        imaginaryPositive)) :=
  (coordinateProtocol Norm.Coordinates.re_sub_sq_le_basic_normSq saved.realBase
    realTolerance realPositive).bind fun real =>
    match real with
    | .error invalid => .pure (.error invalid)
    | .ok realNext =>
        (coordinateProtocol Norm.Coordinates.im_sub_sq_le_basic_normSq
          (saved.imaginaryBase realNext.val (realPrevious saved realTolerance realPositive realNext))
          imaginaryTolerance imaginaryPositive).map fun imaginary =>
            imaginary.map (assemblePaired saved realTolerance realPositive realNext
              imaginaryTolerance imaginaryPositive)

/-- Original-source execution returns the complete paired state built from the same two actual refinements. -/
theorem paired_original {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :
    ((paired saved realTolerance realPositive imaginaryTolerance imaginaryPositive).run
      (original process)).value =
      .ok ⟨saved.request realTolerance realPositive imaginaryTolerance imaginaryPositive, rfl⟩ := by
  unfold paired
  rw [Protocol.bind_run_value, coordinateProtocol_original]
  rw [Protocol.map_run_value, coordinateProtocol_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact (assemblePaired saved realTolerance realPositive _ imaginaryTolerance imaginaryPositive _).property

/-- The paired trace is the real request trace followed by the imaginary trace from that returned real state. -/
theorem paired_original_trace {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :
    let real := State.request Norm.Coordinates.re_sub_sq_le_basic_normSq saved.realBase realTolerance realPositive
    let certified : CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq saved.realBase realTolerance
      realPositive := ⟨real, rfl⟩
    ((paired saved realTolerance realPositive imaginaryTolerance imaginaryPositive).run
      (original process)).trace =
      ((coordinateProtocol Norm.Coordinates.re_sub_sq_le_basic_normSq saved.realBase realTolerance realPositive).run
        (original process)).trace ++
      ((coordinateProtocol Norm.Coordinates.im_sub_sq_le_basic_normSq
        (saved.imaginaryBase real (realPrevious saved realTolerance realPositive certified))
        imaginaryTolerance imaginaryPositive).run (original process)).trace := by
  unfold paired
  rw [Protocol.bind_run_trace, coordinateProtocol_original]
  dsimp only
  rw [Protocol.map_run_trace]

/-- Return the original paired state from the actual two coordinate requests. -/
@[expose] def computation {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :
    Protocol (Request process.State) (Reply process) (Except (Invalid process.State) (Paired process origin)) :=
  (paired saved realTolerance realPositive imaginaryTolerance imaginaryPositive).map
    (fun result => result.map Subtype.val)

/-- Original-source execution returns the complete actual paired Gaussian state. -/
theorem computation_original {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :
    ((computation saved realTolerance realPositive imaginaryTolerance imaginaryPositive).run
      (original process)).value =
        .ok (saved.request realTolerance realPositive imaginaryTolerance imaginaryPositive) := by
  unfold computation
  rw [Protocol.map_run_value, paired_original]
  rfl

/-- A paired request makes exactly two refinement requests and two corresponding ball readbacks. -/
theorem computation_original_count {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :
    ((computation saved realTolerance realPositive imaginaryTolerance imaginaryPositive).run
      (original process)).trace.length = 4 := by
  unfold computation
  rw [Protocol.map_run_trace, paired_original_trace]
  rw [coordinateProtocol_original_trace, coordinateProtocol_original_trace]
  rfl

/-- Exact replay returns the complete paired state without repeating either refinement or ball readback. -/
theorem computation_replay {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance) :
    let program := computation saved realTolerance realPositive imaginaryTolerance imaginaryPositive
    program.replayExact (program.run (original process)).trace =
      .ok (.ok (saved.request realTolerance realPositive imaginaryTolerance imaginaryPositive)) := by
  let program := computation saved realTolerance realPositive imaginaryTolerance imaginaryPositive
  change program.replayExact (program.run (original process)).trace = _
  rw [program.replayExact_run, computation_original]

/-- Replies outside the actual paired request trace preserve its complete result and ordered source trace. -/
theorem payload_erasure {process : Process} [DecidableEq process.State] {origin : process.State}
    (saved : Paired process origin) (realTolerance : Fraction.Rational) (realPositive : 0 < realTolerance)
    (imaginaryTolerance : Fraction.Rational) (imaginaryPositive : 0 < imaginaryTolerance)
    {Payload : Type} (payload : Payload) (outside : Payload → Request process.State → Reply process) :
    let program := computation saved realTolerance realPositive imaginaryTolerance imaginaryPositive
    program.run (Boundary.Trace.overlay (program.run (original process)).trace (outside payload)) =
      program.run (original process) :=
  (computation saved realTolerance realPositive imaginaryTolerance imaginaryPositive).annotation_erasure
    (original process) payload outside

end Purelib.Approximation.Gaussian.Process.Coordinate.Observation

end
