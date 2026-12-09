module

import Purelib.Data.List.Map

-- Exposed protocol constructors retain the exact concatenation and membership certificates.
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
public import Purelib.Data.List.Prefix.Take
import Purelib.Data.Nat.Subtraction
public import Purelib.Computation.Query.Basic
public import Purelib.Computation.Query.Replay
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Finite adaptive query recording and replay

A computation is built from finite pure work, one displayed query, and
sequential composition.  Its executed log is a finite ordered list, not an
enumeration of all possible replies.  A continuation is an executable
procedure which may select its next query from the reply just received.

The recording and replay laws are proved by the constructors.  In particular,
replay has no oracle argument, and agreement on the first run's requested
replies forces the second run's requests as well as its result.  Concrete
clients must keep their fixed control data separate from the oracle passed to
`run`; arbitrary function parameters alone are not claims of computability.
-/

public section

namespace Purelib.Computation.Query

open Purelib.Computation.Query
open Purelib.Data.List

universe u v w x y z

set_option genInjectivity false in
/-- An executable finite query protocol with recording and replay laws.

Running records the ordered trace. Replay consumes exactly that trace while preserving any suffix, and agreement on its
replies determines the whole execution. -/
structure Protocol (Query : Type u) (Reply : Type v) (Value : Type w) where
  /-- Run with an oracle and retain the returned value and trace. -/ run : (Query → Reply) → Basic.Execution Query Reply
    Value
  /-- Consume a trace prefix, returning a value and unused suffix or a concrete error. -/ replay : Basic.Trace Query
    Reply → Except (Replay.ReplayError Query) (Value × Basic.Trace Query Reply)
  /-- Replay of a recorded execution returns its value and leaves any appended suffix. -/ replay_run_suffix : ∀ oracle
    suffix,
    replay ((run oracle).trace ++ suffix) = .ok ((run oracle).value, suffix)
  /-- Every recorded reply equals the reply supplied by the running oracle. -/ answers_run : ∀ oracle, Basic.Answers
    oracle (run oracle).trace
  /-- Agreement on the first run's replies determines the complete second execution. -/ run_of_answers : ∀ first second,
    Basic.Answers second (run first).trace → run second = run first

constructive_injectivity Protocol

namespace Protocol

open _root_.Purelib.Computation.Query renaming Protocol -> Protocol

variable {Query : Type u} {Reply : Type v} {Value : Type w} {Result : Type x}

/-- Return a value without issuing or consuming any queries. -/
@[expose] def pure (value : Value) : Protocol Query Reply Value where
  run _ := ⟨value, []⟩
  replay remaining := .ok (value, remaining)
  replay_run_suffix _ _ := rfl
  answers_run _ _ member := by nomatch member
  run_of_answers _ _ _ := rfl

/-- Issue one query and record its reply.

Replay checks the next recorded query using decidable equality and returns its reply. An empty or mismatched trace
produces the corresponding concrete error. -/
@[expose] def query [DecidableEq Query] (question : Query) : Protocol Query Reply Reply where
  run oracle :=
    let reply := oracle question
    ⟨reply, [⟨question, reply⟩]⟩
  replay
    | [] => .error (.missing question)
    | entry :: rest =>
        if equal : entry.query = question then .ok (entry.reply, rest)
        else .error (.mismatch question entry.query equal)
  replay_run_suffix := by
    intro oracle suffix
    dsimp only [List.cons_append, List.nil_append]
    rw [dite_eq_left rfl]
  answers_run := by
    intro oracle entry member
    cases member with
    | head => rfl
    | tail _ impossible => nomatch impossible
  run_of_answers := by
    intro first second agrees
    have replyEqual : second question = first question :=
      agrees ⟨question, first question⟩ (List.Mem.head [])
    change (⟨second question, [⟨question, second question⟩]⟩ : Basic.Execution Query Reply Reply) = _
    rw [replyEqual]

/-- Compose two query computations in execution order.

The first returned value selects the second computation. Their traces are concatenated with order and multiplicity
preserved; replay passes along the unused suffix. -/
@[expose] def bind (first : Protocol Query Reply Value)
    (next : Value → Protocol Query Reply Result) : Protocol Query Reply Result where
  run oracle :=
    let before := first.run oracle
    let after := (next before.value).run oracle
    ⟨after.value, before.trace.appendTR after.trace⟩
  replay remaining :=
    match first.replay remaining with
    | .error error => .error error
    | .ok (value, rest) => (next value).replay rest
  replay_run_suffix := by
    intro oracle suffix
    dsimp only
    rw [Append.appendTR_eq_append, Append.append_assoc, first.replay_run_suffix]
    exact (next (first.run oracle).value).replay_run_suffix oracle suffix
  answers_run := by
    intro oracle entry member
    dsimp only at member
    rw [Append.appendTR_eq_append] at member
    rcases Membership.mem_append.mp member with before | after
    · exact first.answers_run oracle entry before
    · exact (next (first.run oracle).value).answers_run oracle entry after
  run_of_answers := by
    intro left right agrees
    change Basic.Answers right ((first.run left).trace.appendTR
      ((next (first.run left).value).run left).trace) at agrees
    rw [Append.appendTR_eq_append] at agrees
    have before : first.run right = first.run left := first.run_of_answers left right
      (fun entry member => agrees entry (Membership.mem_append.mpr (Or.inl member)))
    have after : (next (first.run left).value).run right =
        (next (first.run left).value).run left :=
      (next (first.run left).value).run_of_answers left right
        (fun entry member => agrees entry (Membership.mem_append.mpr (Or.inr member)))
    dsimp only
    rw [before, after]

/-- Transform the returned value while preserving the query trace. -/
@[expose] def map (function : Value → Result) (computation : Protocol Query Reply Value) :
    Protocol Query Reply Result := computation.bind fun value => pure (function value)

/-- Finite protocol composition supplies the standard monad operations. -/
instance : Monad (Protocol Query Reply) where
  pure := Protocol.pure
  bind := Protocol.bind
  map := Protocol.map

/-- Retain the complete execution as the returned value, with the same ordered run trace.

Replay preserves the original failure or remainder and records the input prefix
whose length is the input length less the remainder length. For an arbitrary
successful replay, identifying that prefix with the consumed input additionally
requires the original remainder to be a suffix. The protocol laws establish
that property for every recorded run followed by an arbitrary suffix. -/
@[expose] def record (computation : Protocol Query Reply Value) :
    Protocol Query Reply (Basic.Execution Query Reply Value) where
  run oracle :=
    let execution := computation.run oracle
    ⟨execution, execution.trace⟩
  replay input :=
    match computation.replay input with
    | .error error => .error error
    | .ok (value, rest) => .ok (⟨value, Prefix.Take.takeTR (input.lengthTR - rest.lengthTR) input⟩, rest)
  replay_run_suffix := by
    intro oracle suffix
    dsimp only
    rw [computation.replay_run_suffix]
    dsimp only
    rw [Prefix.Take.takeTR_eq_take, Prefix.Take.lengthTR_eq_length, Prefix.Take.lengthTR_eq_length,
      Append.length_append, Purelib.Data.Nat.Subtraction.add_sub_cancel_right, Append.take_length_append]
  answers_run := by
    intro oracle
    exact computation.answers_run oracle
  run_of_answers := by
    intro first second agrees
    have equal := computation.run_of_answers first second agrees
    dsimp only
    rw [equal]

/-- Recording returns the original complete execution on a run. -/
theorem record_run_value (computation : Protocol Query Reply Value) (oracle : Query → Reply) :
    (computation.record.run oracle).value = computation.run oracle := rfl

/-- Recording preserves the original ordered run trace. -/
theorem record_run_trace (computation : Protocol Query Reply Value) (oracle : Query → Reply) :
    (computation.record.run oracle).trace = (computation.run oracle).trace := rfl

/-- Recording preserves an original replay error exactly. -/
theorem record_replay_error (computation : Protocol Query Reply Value)
    (input : Basic.Trace Query Reply) (error : Replay.ReplayError Query)
    (failure : computation.replay input = .error error) :
    computation.record.replay input = .error error := by
  change (match computation.replay input with
    | .error e => .error e
    | .ok (value, rest) => .ok (⟨value, Prefix.Take.takeTR (input.lengthTR - rest.lengthTR) input⟩, rest) :
      Except (Replay.ReplayError Query) (Basic.Execution Query Reply Value × Basic.Trace Query Reply)) = _
  rw [failure]

/-- Recording retains a successful replay's value, remainder and length-derived input prefix. -/
theorem record_replay_success (computation : Protocol Query Reply Value)
    (input rest : Basic.Trace Query Reply) (value : Value)
    (success : computation.replay input = .ok (value, rest)) :
    computation.record.replay input =
      .ok (⟨value, input.take (input.length - rest.length)⟩, rest) := by
  change (match computation.replay input with
    | .error e => .error e
    | .ok (v, remaining) => .ok (⟨v, Prefix.Take.takeTR (input.lengthTR - remaining.lengthTR) input⟩, remaining) :
      Except (Replay.ReplayError Query) (Basic.Execution Query Reply Value × Basic.Trace Query Reply)) = _
  rw [success]
  dsimp only
  rw [Prefix.Take.takeTR_eq_take, Prefix.Take.lengthTR_eq_length, Prefix.Take.lengthTR_eq_length]

/-- If a successful remainder is an input suffix, recording retains its exact original prefix. -/
theorem record_replay_prefix (computation : Protocol Query Reply Value)
    (input before rest : Basic.Trace Query Reply) (value : Value)
    (success : computation.replay input = .ok (value, rest))
    (split : input = before ++ rest) :
    computation.record.replay input = .ok (⟨value, before⟩, rest) := by
  have prefixEq : input.take (input.length - rest.length) = before := by
    rw [split, Append.length_append, Purelib.Data.Nat.Subtraction.add_sub_cancel_right, Append.take_length_append]
  rw [record_replay_success computation input rest value success, prefixEq]

/-- A composed run returns the value of its selected second computation. -/
theorem bind_run_value (first : Protocol Query Reply Value)
    (next : Value → Protocol Query Reply Result) (oracle : Query → Reply) :
    ((first.bind next).run oracle).value = ((next (first.run oracle).value).run oracle).value := rfl

/-- A composed run concatenates the first trace and selected second trace. -/
theorem bind_run_trace (first : Protocol Query Reply Value)
    (next : Value → Protocol Query Reply Result) (oracle : Query → Reply) :
    ((first.bind next).run oracle).trace =
      (first.run oracle).trace ++ ((next (first.run oracle).value).run oracle).trace :=
  Append.appendTR_eq_append _ _

/-- Exact agreement of the preceding execution and its selected continuation preserves the complete composed run.

Only the actual returned value is used to compare the continuations; no
equality of callback functions is assumed or reconstructed.
-/
theorem bind_execution_eq (first second : Protocol Query Reply Value)
    (next other : Value → Protocol Query Reply Result) (oracle : Query → Reply)
    (before : first.run oracle = second.run oracle)
    (after : (next (second.run oracle).value).run oracle = (other (second.run oracle).value).run oracle) :
    (first.bind next).run oracle = (second.bind other).run oracle := by
  apply Basic.Execution.ext
  · rw [bind_run_value, bind_run_value, before, after]
  · rw [bind_run_trace, bind_run_trace, before, after]

/-- Apply a state-dependent query computation a displayed finite number of times.

The next step uses the previous returned state. Recording and replay laws are retained through sequential composition,
including all ordered query occurrences. -/
@[expose] def iterate (step : Value → Protocol Query Reply Value) :
    Nat → Value → Protocol Query Reply Value
  | 0, state => pure state
  | count + 1, state => (step state).bind (iterate step count)

/-- Mapping transforms the returned value by the supplied function. -/
theorem map_run_value (function : Value → Result) (computation : Protocol Query Reply Value)
    (oracle : Query → Reply) :
    ((computation.map function).run oracle).value = function (computation.run oracle).value := rfl

/-- Mapping preserves the complete recorded trace. -/
theorem map_run_trace (function : Value → Result) (computation : Protocol Query Reply Value)
    (oracle : Query → Reply) :
    ((computation.map function).run oracle).trace = (computation.run oracle).trace := by
  rw [map, bind_run_trace]
  exact Append.append_nil _

/-- Mapping equal actual executions preserves their complete transformed execution. -/
theorem map_execution_eq (function : Value → Result) (first second : Protocol Query Reply Value)
    (oracle : Query → Reply) (same : first.run oracle = second.run oracle) :
    (first.map function).run oracle = (second.map function).run oracle :=
  bind_execution_eq first second (fun value => pure (function value))
    (fun value => pure (function value)) oracle same rfl

/-- Pointwise equal transformations preserve the complete execution of a mapped protocol.

Only the actual returned value is compared; the ordered trace is unchanged.
-/
theorem map_execution_pointwise (first second : Value → Result) (program : Protocol Query Reply Value)
    (oracle : Query → Reply) (same : first (program.run oracle).value = second (program.run oracle).value) :
    (program.map first).run oracle = (program.map second).run oracle := by
  apply Basic.Execution.ext
  · rw [map_run_value, map_run_value]
    exact same
  · rw [map_run_trace, map_run_trace]

/-- Successive value transformations preserve the same complete execution as their composition. -/
theorem map_map_execution {Final : Type z} (first : Value → Result) (second : Result → Final)
    (program : Protocol Query Reply Value) (oracle : Query → Reply) :
    ((program.map first).map second).run oracle = (program.map fun value => second (first value)).run oracle := by
  apply Basic.Execution.ext
  · rw [map_run_value, map_run_value, map_run_value]
  · rw [map_run_trace, map_run_trace, map_run_trace]

/-- Pointwise agreement of the executed steps preserves every finite iteration's value and ordered trace. -/
theorem iterate_execution_eq (first second : Value → Protocol Query Reply Value)
    (count : Nat) (state : Value) (oracle : Query → Reply)
    (agree : ∀ value, (first value).run oracle = (second value).run oracle) :
    (iterate first count state).run oracle = (iterate second count state).run oracle := by
  induction count generalizing state with
  | zero => rfl
  | succ count induction =>
      rewrite [iterate, iterate]
      exact bind_execution_eq _ _ _ _ oracle (agree state)
        (induction ((second state).run oracle).value)

/-- Query each supplied occurrence and retain its original question and actual reply.

Structural recursion consumes the retained list in order. Repeated questions
remain separate occurrences, and each reply is used directly in the result.
-/
@[expose] def queryList [DecidableEq Query] : List Query → Protocol Query Reply (List (Query × Reply))
  | [] => .pure []
  | question :: remaining => (query question).bind fun reply =>
      (queryList remaining).map (fun after => (question, reply) :: after)

/-- A query list returns every original occurrence paired with its actual reply. -/
theorem queryList_run_value [DecidableEq Query] (oracle : Query → Reply) : ∀ questions : List Query,
    ((queryList questions).run oracle).value = questions.map (fun question => (question, oracle question))
  | [] => rfl
  | question :: remaining => by
      change (((queryList remaining).map (fun after => (question, oracle question) :: after)).run oracle).value = _
      rw [map_run_value, queryList_run_value oracle remaining]
      rfl

/-- A query list records the complete ordered questions and replies, including repetitions. -/
theorem queryList_run_trace [DecidableEq Query] (oracle : Query → Reply) : ∀ questions : List Query,
    ((queryList questions).run oracle).trace = questions.map (fun question => ⟨question, oracle question⟩)
  | [] => rfl
  | question :: remaining => by
      change (⟨question, oracle question⟩ : Basic.Exchange Query Reply) ::
        (((queryList remaining).map (fun after => (question, oracle question) :: after)).run oracle).trace = _
      rw [map_run_trace, queryList_run_trace oracle remaining]
      rfl

/-- Replay a computation and reject any unused recorded queries.

A successful result consumes the entire supplied finite trace. Missing, mismatched and trailing queries remain
distinguishable errors. -/
@[expose] def replayExact (computation : Protocol Query Reply Value) (trace : Basic.Trace Query Reply) :
    Except (Replay.ReplayError Query) Value :=
  match computation.replay trace with
  | .error error => .error error
  | .ok (value, []) => .ok value
  | .ok (_, entry :: _) => .error (.trailing entry.query)

/-- Exact replay accepts a run's trace and returns its recorded value. -/
theorem replayExact_run (computation : Protocol Query Reply Value) (oracle : Query → Reply) :
    computation.replayExact (computation.run oracle).trace = .ok (computation.run oracle).value := by
  unfold replayExact
  have replay := computation.replay_run_suffix oracle []
  rw [Append.append_nil] at replay
  rw [replay]

/-- Agreement on recorded replies forces equality of the complete run traces. -/
theorem trace_eq_of_answers (computation : Protocol Query Reply Value)
    (first second : Query → Reply) (agrees : Basic.Answers second (computation.run first).trace) :
    (computation.run second).trace = (computation.run first).trace :=
  congrArg Basic.Execution.trace (computation.run_of_answers first second agrees)

/-- Agreement on recorded replies forces equality of the returned values. -/
theorem value_eq_of_answers (computation : Protocol Query Reply Value)
    (first second : Query → Reply) (agrees : Basic.Answers second (computation.run first).trace) :
    (computation.run second).value = (computation.run first).value :=
  congrArg Basic.Execution.value (computation.run_of_answers first second agrees)

set_option genInjectivity false in
/-- Pointwise successful evaluation laws for supplied query procedures.

The relation checks actual returned values. Its composition laws let finite
procedures share their success proofs through checked forwarding layers;
these laws assert no termination or construction admission for a callback.
-/
structure Returns (m : Type u → Type v) [Monad m] where
  /-- The actual action returns this value under the selected evaluation. -/
  Holds : {α : Type u} → m α → α → Prop
  /-- Pure work returns its supplied value. -/
  pure : ∀ {α : Type u} (value : α), Holds (Pure.pure value) value
  /-- Successful sequential actions return the selected continuation's value. -/
  bind : ∀ {α β : Type u} {first : m α} {next : α → m β} {a : α} {b : β},
    Holds first a → Holds (next a) b → Holds (first >>= next) b
  /-- Mapping transforms the actual successful value. -/
  map : ∀ {α β : Type u} (function : α → β) {action : m α} {value : α},
    Holds action value → Holds (function <$> action) (function value)

namespace Returns

/-- Protocol execution supplies pointwise successful-value composition. -/
@[expose] def ofRun {Query : Type w} {Reply : Type x} (oracle : Query → Reply) :
    Returns (Protocol Query Reply : Type u → Type (max u w x)) where
  Holds action value := (action.run oracle).value = value
  pure _ := rfl
  bind := by
    intro α β first next a b before after
    change ((next (first.run oracle).value).run oracle).value = b
    rewrite [before]
    exact after
  map := by
    intro α β function action value same
    change function (action.run oracle).value = function value
    exact congrArg function same

/-- A checked forwarding layer succeeds exactly when its underlying action returns the retained successful value. -/
@[expose] def exceptT {m : Type u → Type v} [Monad m] (laws : Returns m) (Error : Type u) :
    Returns (ExceptT Error m) where
  Holds action value := laws.Holds (ExceptT.run action) (.ok value)
  pure value := laws.pure (Except.ok value)
  bind := by
    intro α β first next a b before after
    change laws.Holds (ExceptT.run first >>= ExceptT.bindCont next) (.ok b)
    apply laws.bind before
    exact after
  map := by
    intro α β function action value same
    change laws.Holds (ExceptT.run action >>= fun result => match result with
      | .ok a => Pure.pure (Except.ok (function a))
      | .error error => Pure.pure (Except.error error)) (.ok (function value))
    apply laws.bind same
    exact laws.pure _

end Returns

end Protocol

/-- A checked outer protocol returning an execution recorded in an inner query domain.

Success retains the inner value and ordered exchanges. Failure carries the
transport error; the enclosing protocol still records its own outer trace. -/
abbrev CheckedRecording (OuterQuery : Type u) (OuterReply : Type v)
    (InnerQuery : Type w) (InnerReply : Type x) (Error : Type y) (Value : Type z) :=
  Protocol OuterQuery OuterReply (Except Error (Basic.Execution InnerQuery InnerReply Value))

namespace CheckedRecording

variable {OuterQuery : Type u} {OuterReply : Type v}
  {InnerQuery : Type w} {InnerReply : Type x} {Error : Type y}
  {Value : Type z} {Result : Type r}

/-- Return a value with an empty inner trace and no outer queries. -/
@[expose] def pure (value : Value) :
    CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value :=
  Protocol.pure (.ok ⟨value, []⟩)

/-- Compose checked recordings in order, stopping at the first error.

On success the first inner value selects the continuation and their inner
traces are concatenated. The underlying protocol independently concatenates the
outer traces, including the outer work that produced an error. -/
@[expose] def bind
    (first : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (next : Value → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result) :
    CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result :=
  Protocol.bind first fun result => match result with
    | .error error => Protocol.pure (.error error)
    | .ok before => Protocol.map (fun result => match result with
      | .error error => .error error
      | .ok after => .ok ⟨after.value, before.trace.appendTR after.trace⟩) (next before.value)

/-- Transform a successful inner value without changing either trace or an error. -/
@[expose] def map (function : Value → Result)
    (computation : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value) :
    CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result :=
  Protocol.map (fun result => match result with
    | .error error => .error error
    | .ok execution => .ok ⟨function execution.value, execution.trace⟩) computation

/-- Forward one inner query and retain its original exchange when forwarding succeeds.

The supplied checked forwarding protocol runs once. Its outer trace is retained
on both branches, while a transport error produces no successful inner execution. -/
@[expose] def query
    (forward : InnerQuery → Protocol OuterQuery OuterReply (Except Error InnerReply))
    (question : InnerQuery) :
    CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error InnerReply :=
  (forward question).map fun result => match result with
    | .error error => .error error
    | .ok reply => .ok ⟨reply, [⟨question, reply⟩]⟩

/-- Checked composition supplies monadic sequencing with both ordered traces. -/
instance : Monad (CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error) where
  pure := CheckedRecording.pure
  bind := CheckedRecording.bind
  map := CheckedRecording.map

/-- A pure recording returns its value and an empty inner trace. -/
theorem pure_run_value (value : Value) (oracle : OuterQuery → OuterReply) :
    ((pure value : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value).run oracle).value =
      .ok ⟨value, []⟩ := rfl

/-- A pure recording issues no outer queries. -/
theorem pure_run_trace (value : Value) (oracle : OuterQuery → OuterReply) :
    ((pure value : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value).run oracle).trace =
      [] := rfl

/-- A failed first recording returns its error without running the continuation. -/
theorem bind_run_error
    (first : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (next : Value → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result)
    (oracle : OuterQuery → OuterReply) (error : Error)
    (failure : (first.run oracle).value = .error error) :
    ((bind first next).run oracle).value = .error error := by
  rw [bind, Protocol.bind_run_value, failure]
  rfl

/-- A failed first recording retains exactly its outer trace. -/
theorem bind_run_error_trace
    (first : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (next : Value → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result)
    (oracle : OuterQuery → OuterReply) (error : Error)
    (failure : (first.run oracle).value = .error error) :
    ((bind first next).run oracle).trace = (first.run oracle).trace := by
  rw [bind, Protocol.bind_run_trace, failure]
  exact Append.append_nil _

/-- A successful first recording combines its inner trace with the selected continuation. -/
theorem bind_run_success
    (first : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (next : Value → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result)
    (oracle : OuterQuery → OuterReply) (before : Basic.Execution InnerQuery InnerReply Value)
    (success : (first.run oracle).value = .ok before) :
    ((bind first next).run oracle).value =
      (match ((next before.value).run oracle).value with
       | .error error => .error error
       | .ok after => .ok ⟨after.value, before.trace ++ after.trace⟩) := by
  rw [bind, Protocol.bind_run_value, success, Protocol.map_run_value]
  cases ((next before.value).run oracle).value with
  | error => rfl
  | ok after =>
      dsimp only
      rw [Append.appendTR_eq_append]

/-- After a successful first recording, outer traces are concatenated in execution order. -/
theorem bind_run_success_trace
    (first : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (next : Value → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result)
    (oracle : OuterQuery → OuterReply) (before : Basic.Execution InnerQuery InnerReply Value)
    (success : (first.run oracle).value = .ok before) :
    ((bind first next).run oracle).trace =
      (first.run oracle).trace ++ ((next before.value).run oracle).trace := by
  rw [bind, Protocol.bind_run_trace, success, Protocol.map_run_trace]

/-- Mapping transforms exactly the successful inner value and preserves the inner trace. -/
theorem map_run_value (function : Value → Result)
    (computation : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (oracle : OuterQuery → OuterReply) :
    ((map function computation).run oracle).value =
      (match (computation.run oracle).value with
       | .error error => .error error
       | .ok execution => .ok ⟨function execution.value, execution.trace⟩) := rfl

/-- Matching executions remain equal after mapping their returned values. -/
theorem map_run_agreement (function : Value → Result)
    (recorded : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (direct : Protocol InnerQuery InnerReply Value) (outer : OuterQuery → OuterReply)
    (inner : InnerQuery → InnerReply) (same : (recorded.run outer).value = .ok (direct.run inner)) :
    ((map function recorded).run outer).value = .ok ((direct.map function).run inner) := by
  rw [map_run_value, same]
  apply congrArg Except.ok
  apply Basic.Execution.ext
  · exact (Protocol.map_run_value function direct inner).symm
  · exact (Protocol.map_run_trace function direct inner).symm

/-- Matching actual first and continuation executions preserve a composed inner execution.

The continuation agreement is required only for the value actually returned
by the direct first execution; no equality of callback functions is assumed. -/
theorem bind_run_agreement
    (first : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (next : Value → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result)
    (direct : Protocol InnerQuery InnerReply Value) (other : Value → Protocol InnerQuery InnerReply Result)
    (outer : OuterQuery → OuterReply) (inner : InnerQuery → InnerReply)
    (before : (first.run outer).value = .ok (direct.run inner))
    (after : ((next (direct.run inner).value).run outer).value =
      .ok ((other (direct.run inner).value).run inner)) :
    ((bind first next).run outer).value = .ok ((direct.bind other).run inner) := by
  rw [bind_run_success first next outer (direct.run inner) before, after]
  apply congrArg Except.ok
  apply Basic.Execution.ext
  · exact (Protocol.bind_run_value direct other inner).symm
  · exact (Protocol.bind_run_trace direct other inner).symm

/-- Mapping preserves the outer trace. -/
theorem map_run_trace (function : Value → Result)
    (computation : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (oracle : OuterQuery → OuterReply) :
    ((map function computation).run oracle).trace = (computation.run oracle).trace :=
  Protocol.map_run_trace _ _ _

/-- A mapped recording preserves an established correspondence of ordered exchanges. -/
theorem map_run_trace_agreement (function : Value → Result)
    (recorded : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (direct : Protocol InnerQuery InnerReply Value) (outer : OuterQuery → OuterReply)
    (inner : InnerQuery → InnerReply)
    (translate : Basic.Exchange InnerQuery InnerReply → Basic.Exchange OuterQuery OuterReply)
    (same : (recorded.run outer).trace = (direct.run inner).trace.map translate) :
    ((map function recorded).run outer).trace = ((direct.map function).run inner).trace.map translate := by
  rw [map_run_trace, Protocol.map_run_trace, same]

/-- Corresponding first and selected continuation traces compose in their original order. -/
theorem bind_run_trace_agreement
    (first : CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Value)
    (next : Value → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error Result)
    (direct : Protocol InnerQuery InnerReply Value) (other : Value → Protocol InnerQuery InnerReply Result)
    (outer : OuterQuery → OuterReply) (inner : InnerQuery → InnerReply)
    (translate : Basic.Exchange InnerQuery InnerReply → Basic.Exchange OuterQuery OuterReply)
    (before : (first.run outer).value = .ok (direct.run inner))
    (beforeTrace : (first.run outer).trace = (direct.run inner).trace.map translate)
    (afterTrace : ((next (direct.run inner).value).run outer).trace =
      ((other (direct.run inner).value).run inner).trace.map translate) :
    ((bind first next).run outer).trace = ((direct.bind other).run inner).trace.map translate := by
  rw [bind_run_success_trace first next outer (direct.run inner) before, Protocol.bind_run_trace,
    Purelib.Data.List.Map.map_append, beforeTrace, afterTrace]

/-- A forwarded query returns its error or the actual inner exchange. -/
theorem query_run_value
    (forward : InnerQuery → Protocol OuterQuery OuterReply (Except Error InnerReply))
    (question : InnerQuery) (oracle : OuterQuery → OuterReply) :
    ((query forward question).run oracle).value =
      (match ((forward question).run oracle).value with
       | .error error => .error error
       | .ok reply => .ok ⟨reply, [⟨question, reply⟩]⟩) := rfl

/-- A forwarded query preserves exactly the forwarding protocol's outer trace. -/
theorem query_run_trace
    (forward : InnerQuery → Protocol OuterQuery OuterReply (Except Error InnerReply))
    (question : InnerQuery) (oracle : OuterQuery → OuterReply) :
    ((query forward question).run oracle).trace = ((forward question).run oracle).trace :=
  Protocol.map_run_trace _ _ _

end CheckedRecording

end Purelib.Computation.Query

end
