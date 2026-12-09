module
import Purelib.Data.List.Append

public import Purelib.Integration.Cell.Source.Comparison.Observation
import Purelib.Data.List.Flatten

/-!
# Reusing exact common-point observations

The original comparison's queries are answered from the supplied banks when
their source owner and rational tag match. Other questions retain the original
checked source boundary. The finite common-refinement protocol retains its
own parent occurrences and consumes each returned reading.
-/

public section

namespace Purelib.Integration.SourceFrontier.Comparison.Observation.Cache

open Purelib.Computation.Query
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Integration.Partition

/-- Select the actual cached source point at a tag, or the original source observation on a miss. -/
@[expose] def answerPoint (source : Fraction.Rational → Fraction.Rational)
    (bank : List (SourcePoint source)) (point : Fraction.Rational) : SourcePoint source :=
  match SourcePoint.findCached bank point with
  | some found => found.val
  | none => originalPoint source point

/-- The selected cached or original source point retains the requested rational tag. -/
theorem answerPoint_tag (source : Fraction.Rational → Fraction.Rational)
    (bank : List (SourcePoint source)) (point : Fraction.Rational) :
    (answerPoint source bank point).point = point := by
  unfold answerPoint
  cases SourcePoint.findCached bank point with
  | none => rfl
  | some found => exact found.property

/-- Answer each original owner from its own retained bank or its original source. -/
@[expose] def answer {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource)) :
    Query → Reply leftSource rightSource
  | .inl point => .inl (answerPoint leftSource leftBank point)
  | .inr point => .inr (answerPoint rightSource rightBank point)

/-- Find an actual saved point belonging to the requested source owner and tag. -/
@[expose] def cachedReply {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource)) :
    Query → Option (Reply leftSource rightSource)
  | .inl point => (SourcePoint.findCached leftBank point).map fun found => .inl found.val
  | .inr point => (SourcePoint.findCached rightBank point).map fun found => .inr found.val

/-- Reuse a saved point or forward a miss through the supplied checked handler.

The returned execution records the exact cache-miss request and reply. A hit
retains the actual saved point with an empty miss trace, without invoking the
handler or repeating the cache lookup. -/
@[expose] def handlerWith {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (question : Query) : Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query (Reply leftSource rightSource) (Reply leftSource rightSource))) :=
  match cachedReply leftBank rightBank question with
  | some found => .pure (.ok ⟨found, []⟩)
  | none => (forward question).map fun returned => returned.map fun reply => ⟨reply, [⟨question, reply⟩]⟩

/-- A saved point produces no cache-miss request and does not call the handler. -/
theorem handlerWith_hit {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (question : Query) (reply : Reply leftSource rightSource)
    (found : cachedReply leftBank rightBank question = some reply) :
    handlerWith leftBank rightBank forward question = .pure (.ok ⟨reply, []⟩) := by
  unfold handlerWith
  rw [found]

/-- A cache miss retains the checked handler's actual reply at the original question. -/
theorem handlerWith_miss {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (question : Query) (missing : cachedReply leftBank rightBank question = none) :
    handlerWith leftBank rightBank forward question =
      (forward question).map (fun returned => returned.map fun reply => ⟨reply, [⟨question, reply⟩]⟩) := by
  unfold handlerWith
  rw [missing]

/-- A cache hit returns the actual saved reply without an inner or outer request. -/
theorem handlerWith_hit_run {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (question : Query) (reply : Reply leftSource rightSource)
    (found : cachedReply leftBank rightBank question = some reply) (oracle : OuterQuestion → OuterReply) :
    (handlerWith leftBank rightBank forward question).run oracle = ⟨.ok ⟨reply, []⟩, []⟩ := by
  rw [handlerWith_hit leftBank rightBank forward question reply found]
  rfl

/-- A cache miss retains the exact forwarded execution and its actual reply.

The inner trace contains the original miss only when forwarding succeeds;
the outer trace is the forwarder's complete trace, including on failure. -/
theorem handlerWith_miss_run {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (question : Query) (missing : cachedReply leftBank rightBank question = none)
    (oracle : OuterQuestion → OuterReply) :
    (handlerWith leftBank rightBank forward question).run oracle =
      ⟨((forward question).run oracle).value.map (fun reply => ⟨reply, [⟨question, reply⟩]⟩),
        ((forward question).run oracle).trace⟩ := by
  rw [handlerWith_miss leftBank rightBank forward question missing]
  apply Basic.Execution.ext
  · exact Protocol.map_run_value _ _ _
  · exact Protocol.map_run_trace _ _ _

/-- A failed forwarded left miss stops the pair before requesting the right reading.

The result retains the forwarder's exact failure and complete outer trace. The
left parent and left saved bank are consulted at their original point; no
successful inner miss or later right request is constructed on this branch. -/
theorem readPairWith_left_forward_error {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational)
    (oracle : OuterQuestion → OuterReply) (error : Error)
    (unsaved : left.savedReading point = none)
    (missing : cachedReply leftBank rightBank (.inl point) = none)
    (failed : ((forward (.inl point)).run oracle).value = .error error) :
    (readPairWith (handlerWith leftBank rightBank forward) (fun execution => execution.value)
      left right point).run oracle = ⟨.error error, ((forward (.inl point)).run oracle).trace⟩ := by
  unfold readPairWith readPairUsing
  apply Basic.Execution.ext
  · simp only [Protocol.bind_run_value, readPointWith, unsaved,
      handlerWith_miss leftBank rightBank forward (.inl point) missing,
      Protocol.map_run_value, failed, Except.map, Protocol.pure, -eq_self, -iff_self]
    rfl
  · simp only [Protocol.bind_run_trace, readPointWith, unsaved,
      handlerWith_miss leftBank rightBank forward (.inl point) missing,
      Protocol.map_run_value, Protocol.map_run_trace, failed, Except.map, Protocol.pure,
      Append.append_nil, -eq_self, -iff_self]
    rfl

/-- Reuse the actual cached reply or issue the original question through a finite protocol. -/
@[expose] def protocolHandler {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (question : Query) : Protocol Query (Reply leftSource rightSource) (Except Empty (Reply leftSource rightSource)) :=
  (handlerWith leftBank rightBank (fun query => (Protocol.query query).map Except.ok) question).map fun returned =>
    returned.map fun execution => execution.value

/-- Original source replies return the selected saved point or the original source point. -/
theorem protocolHandler_original {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource)) (question : Query) :
    ((protocolHandler leftBank rightBank question).run (originalReply leftSource rightSource)).value =
      .ok (answer leftBank rightBank question) := by
  cases question with
  | inl point =>
      unfold protocolHandler handlerWith cachedReply answer answerPoint
      dsimp only
      cases SourcePoint.findCached leftBank point <;> rfl
  | inr point =>
      unfold protocolHandler handlerWith cachedReply answer answerPoint
      dsimp only
      cases SourcePoint.findCached rightBank point <;> rfl

/-- Compare original frontiers through checked cache-miss requests.

Each cache hit retains the selected original point. Each miss retains the
actual forwarded question and reply, and the returned execution concatenates
those miss exchanges in their original order without repeating the lookup.
A failed forward stops the comparison and retains the outer protocol trace. -/
@[expose] def executionWith {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query (Reply leftSource rightSource) (Except Failure (Certified left right)))) :=
  (certifiedWith (handlerWith leftBank rightBank forward) (fun execution => execution.value) left right).map
    fun returned => returned.map fun execution =>
      ⟨execution.value, execution.trace.flatMap fun exchange => exchange.reply.trace⟩

set_option genInjectivity false in
/-- The actual cached or forwarded reply and its original forwarding execution. -/
structure RecordedReply (leftSource rightSource : Fraction.Rational → Fraction.Rational)
    (Question Reply Error : Type) where
  /-- Whether this reply required forwarding rather than a cache hit. -/ missed : Bool
  /-- The returned reply or source error, with its actual ordered forwarding trace. -/ execution :
    Basic.Execution Question Reply (Except Error (Observation.Reply leftSource rightSource))

/-- Reuse an actual saved point or retain one forwarded response and its original execution. -/
@[expose] def recordedHandler {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (question : Query) : Protocol OuterQuestion OuterReply
      (Except Error (RecordedReply leftSource rightSource Question Reply SourceError)) :=
  match cachedReply leftBank rightBank question with
  | some found => .pure (.ok ⟨false, ⟨.ok found, []⟩⟩)
  | none => (forward question).map fun returned => returned.map fun execution => ⟨true, execution⟩

/-- A recorded cache hit returns the saved reply without any forwarded requests. -/
private theorem recordedHandler_run_hit {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (question : Query) (oracle : OuterQuestion → OuterReply)
    (reply : Observation.Reply leftSource rightSource)
    (found : cachedReply leftBank rightBank question = some reply) :
    (recordedHandler leftBank rightBank forward question).run oracle =
      ⟨.ok ⟨false, ⟨.ok reply, []⟩⟩, []⟩ := by
  unfold recordedHandler
  rw [found]
  rfl

/-- A recorded cache miss retains the actual forwarding result and its ordered trace. -/
private theorem recordedHandler_run_miss {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (question : Query) (oracle : OuterQuestion → OuterReply)
    (found : cachedReply leftBank rightBank question = none) :
    (recordedHandler leftBank rightBank forward question).run oracle =
      ⟨((forward question).run oracle).value.map (fun execution => ⟨true, execution⟩),
        ((forward question).run oracle).trace⟩ := by
  unfold recordedHandler
  rw [found]
  apply Basic.Execution.ext
  · rw [Protocol.map_run_value]
  · rw [Protocol.map_run_trace]

/-- A recorded source failure comes from an actual cache miss.

The cached branch always returns its original successful point; only a
forwarded result can retain a source failure. -/
theorem recordedHandler_source_error {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (question : Query) (oracle : OuterQuestion → OuterReply)
    (recorded : RecordedReply leftSource rightSource Question Reply SourceError) (failure : SourceError)
    (returned : ((recordedHandler leftBank rightBank forward question).run oracle).value = .ok recorded)
    (failed : recorded.execution.value = .error failure) :
    cachedReply leftBank rightBank question = none ∧ recorded.missed = true := by
  cases found : cachedReply leftBank rightBank question with
  | some point =>
      rw [recordedHandler_run_hit leftBank rightBank forward question oracle point found] at returned
      cases returned
      cases failed
  | none =>
      constructor
      · rfl
      · rw [recordedHandler_run_miss leftBank rightBank forward question oracle found] at returned
        cases response : ((forward question).run oracle).value with
        | error error => rw [response] at returned; cases returned
        | ok execution => rw [response] at returned; cases returned; rfl

/-- Execute the cached comparison while retaining each actual forwarded execution.

An outer forwarding failure stops the protocol and retains its outer trace.
A source failure is returned with the original accumulated forwarding trace.
On success the comparison retains its actual cache-miss questions and replies,
while the enclosing execution retains the original forwarding exchanges. -/
@[expose] def executionRecordedWith {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError
        (Basic.Execution Query (Observation.Reply leftSource rightSource) (Except Failure (Certified left right)))))) :=
  (certifiedUsing (recordedHandler leftBank rightBank forward)
    (fun response => response.execution.value.toOption) left right).map fun returned =>
      returned.map fun execution =>
        let originalTrace := execution.trace.flatMap fun exchange => exchange.reply.execution.trace
        let failures := execution.trace.filterMap fun exchange => match exchange.reply.execution.value with
          | .error failure => some failure
          | .ok _ => none
        match failures with
        | failure :: _ => ⟨.error failure, originalTrace⟩
        | [] =>
            let misses := execution.trace.filterMap fun exchange =>
              if exchange.reply.missed then
                match exchange.reply.execution.value with
                | .error _ => none
                | .ok reply => some ⟨exchange.query, reply⟩
              else none
            ⟨.ok ⟨execution.value, misses⟩, originalTrace⟩

/-- Original forwarded replies complete the finite recorded comparison with the retained banks.

The callback supplies its actual forwarding trace for each original reply. The
returned executions retain those traces; the value is assembled from the
same accepted source points. -/
theorem executionRecordedWith_original {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply) (traces : Query → Basic.Trace Question Reply)
    (forwarded : ∀ question, ((forward question).run oracle).value =
      .ok ⟨.ok (originalReply leftSource rightSource question), traces question⟩) :
    ∃ outer inner,
      ((executionRecordedWith leftBank rightBank forward left right).run oracle).value = .ok outer ∧
      outer.value = .ok inner ∧ inner.value = .ok ⟨commonReadings left right, rfl⟩ := by
  let handler := recordedHandler leftBank rightBank forward
  let expected : Query → RecordedReply leftSource rightSource Question Reply SourceError :=
    fun question => match cachedReply leftBank rightBank question with
      | some reply => ⟨false, ⟨.ok reply, []⟩⟩
      | none => ⟨true, ⟨.ok (originalReply leftSource rightSource question), traces question⟩⟩
  have returned (question : Query) : ((handler question).run oracle).value = .ok (expected question) := by
    unfold handler expected recordedHandler
    cases found : cachedReply leftBank rightBank question with
    | none =>
        simp only [Protocol.map_run_value, forwarded, Except.map, -eq_self, -iff_self]
        rfl
    | some reply => rfl
  let project := fun response : RecordedReply leftSource rightSource Question Reply SourceError =>
    response.execution.value.toOption
  have leftProjected (point : Fraction.Rational) :
      project (expected (.inl point)) = some (.inl (answerPoint leftSource leftBank point)) := by
    unfold project expected cachedReply answerPoint
    dsimp only
    cases SourcePoint.findCached leftBank point <;> rfl
  have rightProjected (point : Fraction.Rational) :
      project (expected (.inr point)) = some (.inr (answerPoint rightSource rightBank point)) := by
    unfold project expected cachedReply answerPoint
    dsimp only
    cases SourcePoint.findCached rightBank point <;> rfl
  have good := certifiedUsing_answer handler project left right oracle
    (fun point => expected (.inl point)) (fun point => expected (.inr point))
    (answerPoint leftSource leftBank) (answerPoint rightSource rightBank)
    (fun point => returned (.inl point)) leftProjected (answerPoint_tag leftSource leftBank)
    (fun point => returned (.inr point)) rightProjected (answerPoint_tag rightSource rightBank)
  cases run : ((certifiedUsing handler project left right).run oracle).value with
  | error failure =>
      rw [run] at good
      cases good
  | ok execution =>
      rw [run] at good
      have value : execution.value = .ok ⟨commonReadings left right, rfl⟩ := Except.ok.inj good
      have accepted (exchange : Basic.Exchange Query (RecordedReply leftSource rightSource Question Reply SourceError))
          (member : exchange ∈ execution.trace) : project exchange.reply ≠ none := by
        intro rejected
        have failure := (certifiedUsing_rejected handler project left right oracle execution run
          exchange member rejected).2
        rw [value] at failure
        cases failure
      have noFailures : execution.trace.filterMap (fun exchange => match exchange.reply.execution.value with
          | .error failure => some failure
          | .ok _ => none) = [] := by
        have allAccepted : ∀ entries : List (Basic.Exchange Query
            (RecordedReply leftSource rightSource Question Reply SourceError)),
            (∀ exchange, exchange ∈ entries → project exchange.reply ≠ none) →
            entries.filterMap (fun exchange => match exchange.reply.execution.value with
              | .error failure => some failure
              | .ok _ => none) = [] := by
          intro entries
          induction entries with
          | nil => intro _; rfl
          | cons first rest ih =>
              intro every
              have head := every first (List.Mem.head rest)
              have tail := ih (fun exchange member => every exchange (List.Mem.tail first member))
              cases result : first.reply.execution.value with
              | error failure =>
                  change first.reply.execution.value.toOption ≠ none at head
                  rw [result] at head
                  exact False.elim (head rfl)
              | ok reply =>
                  simp only [List.filterMap_cons, result, tail, -eq_self, -iff_self]
                  rfl
        exact allAccepted execution.trace accepted
      unfold executionRecordedWith
      dsimp only [handler, project] at run
      rw [Protocol.map_run_value, run]
      let misses : Basic.Trace Query (Observation.Reply leftSource rightSource) :=
        execution.trace.filterMap fun exchange =>
        if exchange.reply.missed then
          match exchange.reply.execution.value with
          | .error _ => none
          | .ok reply => some ⟨exchange.query, reply⟩
        else none
      let inner : Basic.Execution Query (Observation.Reply leftSource rightSource)
          (Except Failure (Certified left right)) := ⟨execution.value, misses⟩
      let outer : Basic.Execution Question Reply (Except SourceError
          (Basic.Execution Query (Observation.Reply leftSource rightSource) (Except Failure (Certified left right)))) :=
        ⟨.ok inner, execution.trace.flatMap fun exchange => exchange.reply.execution.trace⟩
      refine ⟨outer, inner, ?_, rfl, value⟩
      simp only [Except.map, -eq_self, -iff_self]
      split
      next failure rest found =>
        have impossible : failure :: rest = [] := found.symm.trans noFailures
        cases impossible
      next => rfl

/-- Equal forwarded runs preserve the complete cached comparison and both traces. -/
theorem executionRecordedWith_execution_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (first second : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (same : ∀ question, (first question).run oracle = (second question).run oracle) :
    (executionRecordedWith leftBank rightBank first left right).run oracle =
      (executionRecordedWith leftBank rightBank second left right).run oracle := by
  unfold executionRecordedWith
  apply Protocol.map_execution_eq
  apply certifiedUsing_execution_congr
  intro question
  unfold recordedHandler
  cases cachedReply leftBank rightBank question with
  | none => exact Protocol.map_execution_eq _ _ _ oracle (same question)
  | some reply => rfl

/-- A recorded comparison preserves the outer forwarding trace. -/
theorem executionRecordedWith_run_trace {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply) :
    ((executionRecordedWith leftBank rightBank forward left right).run oracle).trace =
      ((certifiedUsing (recordedHandler leftBank rightBank forward)
        (fun response => response.execution.value.toOption) left right).run oracle).trace :=
  Protocol.map_run_trace _ _ _

/-- A transport failure remains distinct from source and comparison failures.

This is the error returned by the actual checked forwarding protocol. Its
enclosing trace is retained by `executionRecordedWith_run_trace`. -/
theorem executionRecordedWith_transport_error {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply) (failure : Error)
    (returned : ((certifiedUsing (recordedHandler leftBank rightBank forward)
      (fun response => response.execution.value.toOption) left right).run oracle).value = .error failure) :
    ((executionRecordedWith leftBank rightBank forward left right).run oracle).value = .error failure := by
  unfold executionRecordedWith
  rw [Protocol.map_run_value, returned]
  rfl

/-- A final source failure retains the full original forwarding prefix.

The preceding recorded responses must be source successes and the final
response must be the actual source failure. The certified comparison's
separate stopping invariant supplies this shape for a failed projection. -/
theorem executionRecordedWith_source_error {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (before : List (Basic.Exchange Query (RecordedReply leftSource rightSource Question Reply SourceError)))
    (failed : Basic.Exchange Query (RecordedReply leftSource rightSource Question Reply SourceError))
    (failure : SourceError)
    (execution : Basic.Execution Query (RecordedReply leftSource rightSource Question Reply SourceError)
      (Except Failure (Certified left right)))
    (returned : ((certifiedUsing (recordedHandler leftBank rightBank forward)
      (fun response => response.execution.value.toOption) left right).run oracle).value = .ok execution)
    (trace : execution.trace = before ++ [failed])
    (earlier : ∀ exchange, exchange ∈ before → ∃ reply, exchange.reply.execution.value = .ok reply)
    (last : failed.reply.execution.value = .error failure) :
    ((executionRecordedWith leftBank rightBank forward left right).run oracle).value =
      .ok ⟨.error failure, (before.flatMap fun exchange => exchange.reply.execution.trace) ++
        failed.reply.execution.trace⟩ := by
  have filtered : ∀ entries : List (Basic.Exchange Query
      (RecordedReply leftSource rightSource Question Reply SourceError)),
      (∀ exchange, exchange ∈ entries → ∃ reply, exchange.reply.execution.value = .ok reply) →
      ((entries ++ [failed]).filterMap fun exchange => match exchange.reply.execution.value with
        | .error failure => some failure | .ok _ => none) = [failure] := by
    intro entries
    induction entries with
    | nil =>
        intro _
        change ([failed].filterMap fun exchange => match exchange.reply.execution.value with
          | .error error => some error | .ok _ => none) = [failure]
        simp only [List.filterMap_cons, last, List.filterMap_nil, -eq_self, -iff_self]
        rfl
    | cons head tail inductionHypothesis =>
        intro good
        obtain ⟨reply, headGood⟩ := good head (List.Mem.head tail)
        have tailGood : ∀ exchange, exchange ∈ tail → ∃ reply, exchange.reply.execution.value = .ok reply := by
          intro exchange member
          exact good exchange (List.Mem.tail head member)
        change ((head :: (tail ++ [failed])).filterMap fun exchange =>
          match exchange.reply.execution.value with | .error failure => some failure | .ok _ => none) = [failure]
        rw [List.filterMap_cons, headGood]
        exact inductionHypothesis tailGood
  have flattened : ((before ++ [failed]).flatMap fun exchange => exchange.reply.execution.trace) =
      (before.flatMap fun exchange => exchange.reply.execution.trace) ++ failed.reply.execution.trace := by
    rw [Purelib.Data.List.Flatten.flatMap_append]
    change (before.flatMap fun exchange => exchange.reply.execution.trace) ++
      (failed.reply.execution.trace ++ []) = _
    rw [Append.append_nil]
  unfold executionRecordedWith
  rw [Protocol.map_run_value, returned]
  simp only [Except.map, -eq_self, -iff_self]
  erw [trace, filtered before earlier, flattened]

/-- A source failure is the final recorded comparison occurrence.

Every earlier response is a source success. The wrapper returns the actual
failure and all original forwarding exchanges through the failing occurrence. -/
theorem executionRecordedWith_source_error_at {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Question Reply Error SourceError : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Question Reply (Except SourceError (Observation.Reply leftSource rightSource)))))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (execution : Basic.Execution Query (RecordedReply leftSource rightSource Question Reply SourceError)
      (Except Failure (Certified left right)))
    (returned : ((certifiedUsing (recordedHandler leftBank rightBank forward)
      (fun response => response.execution.value.toOption) left right).run oracle).value = .ok execution)
    (failed : Basic.Exchange Query (RecordedReply leftSource rightSource Question Reply SourceError))
    (member : failed ∈ execution.trace) (failure : SourceError)
    (last : failed.reply.execution.value = .error failure) :
    ∃ before, execution.trace = before ++ [failed] ∧
      (∀ exchange, exchange ∈ before → ∃ reply, exchange.reply.execution.value = .ok reply) ∧
      execution.value = .error (.owner failed.query) ∧
      ((executionRecordedWith leftBank rightBank forward left right).run oracle).value =
        .ok ⟨.error failure, (before.flatMap fun exchange => exchange.reply.execution.trace) ++
          failed.reply.execution.trace⟩ := by
  have rejected : failed.reply.execution.value.toOption = none := by
    rw [last]
    rfl
  obtain ⟨⟨before, trace, clean⟩, owner⟩ := certifiedUsing_rejected
    (recordedHandler leftBank rightBank forward) (fun response => response.execution.value.toOption)
    left right oracle execution returned failed member rejected
  have earlier : ∀ exchange, exchange ∈ before → ∃ reply, exchange.reply.execution.value = .ok reply := by
    intro exchange present
    cases value : exchange.reply.execution.value with
    | error error =>
        have valid := clean exchange present
        change exchange.reply.execution.value.toOption ≠ none at valid
        rw [value] at valid
        exact (valid rfl).elim
    | ok reply => exact ⟨reply, rfl⟩
  exact ⟨before, trace, earlier, owner,
    executionRecordedWith_source_error leftBank rightBank forward left right oracle before failed
      failure execution returned trace earlier last⟩

/-- Equal forwarded results preserve the complete cached comparison execution.

This compares the actual result and ordered cache-miss request/reply trace,
including retained failure results. The forwarders may have different outer
traces, which remain available from their own protocol executions. -/
theorem executionWith_value_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {Error Question₁ Reply₁ Question₂ Reply₂ : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (first : Query → Protocol Question₁ Reply₁ (Except Error (Reply leftSource rightSource)))
    (second : Query → Protocol Question₂ Reply₂ (Except Error (Reply leftSource rightSource)))
    (oracle₁ : Question₁ → Reply₁) (oracle₂ : Question₂ → Reply₂)
    (agree : ∀ question, ((first question).run oracle₁).value = ((second question).run oracle₂).value)
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    ((executionWith leftBank rightBank first left right).run oracle₁).value =
      ((executionWith leftBank rightBank second left right).run oracle₂).value := by
  have handlers (question : Query) :
      ((handlerWith leftBank rightBank first question).run oracle₁).value =
        ((handlerWith leftBank rightBank second question).run oracle₂).value := by
    unfold handlerWith
    cases cachedReply leftBank rightBank question with
    | none => rw [Protocol.map_run_value, Protocol.map_run_value, agree]
    | some found => rfl
  unfold executionWith
  rw [Protocol.map_run_value, Protocol.map_run_value,
    certifiedWith_value_congr _ _ oracle₁ oracle₂ handlers]

/-- Original forwarded replies recover the original certified common comparison.

The returned successful execution retains its actual cache-miss trace. This
law identifies its value; it does not identify the inner or outer traces. -/
theorem executionWith_original {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {OuterQuestion OuterReply Error : Type}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (forward : Query → Protocol OuterQuestion OuterReply (Except Error (Reply leftSource rightSource)))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (forwarded : ∀ question, ((forward question).run oracle).value =
      .ok (originalReply leftSource rightSource question)) :
    ((executionWith leftBank rightBank forward left right).run oracle).value.map
      (fun execution => execution.value) = .ok (.ok ⟨commonReadings left right, rfl⟩) := by
  let expected : Query → Basic.Execution Query (Reply leftSource rightSource) (Reply leftSource rightSource) :=
    fun question => match cachedReply leftBank rightBank question with
      | some reply => ⟨reply, []⟩
      | none => ⟨originalReply leftSource rightSource question,
          [⟨question, originalReply leftSource rightSource question⟩]⟩
  have returned (question : Query) :
      ((handlerWith leftBank rightBank forward question).run oracle).value = .ok (expected question) := by
    unfold handlerWith expected
    cases found : cachedReply leftBank rightBank question with
    | none =>
        simp only [Protocol.map_run_value, forwarded, Except.map, -eq_self, -iff_self]
        rfl
    | some reply => rfl
  have leftProjected (point : Fraction.Rational) :
      (expected (.inl point)).value = .inl (answerPoint leftSource leftBank point) := by
    unfold expected cachedReply answerPoint
    dsimp only
    cases SourcePoint.findCached leftBank point <;> rfl
  have rightProjected (point : Fraction.Rational) :
      (expected (.inr point)).value = .inr (answerPoint rightSource rightBank point) := by
    unfold expected cachedReply answerPoint
    dsimp only
    cases SourcePoint.findCached rightBank point <;> rfl
  have good := certifiedWith_answer (handlerWith leftBank rightBank forward) (fun execution => execution.value)
    left right oracle (fun point => expected (.inl point)) (fun point => expected (.inr point))
    (answerPoint leftSource leftBank) (answerPoint rightSource rightBank)
    (fun point => returned (.inl point)) leftProjected (answerPoint_tag leftSource leftBank)
    (fun point => returned (.inr point)) rightProjected (answerPoint_tag rightSource rightBank)
  unfold executionWith
  rw [Protocol.map_run_value]
  cases result : ((certifiedWith (handlerWith leftBank rightBank forward)
      (fun execution => execution.value) left right).run oracle).value with
  | error failure =>
      rw [result] at good
      cases good
  | ok execution =>
      rw [result] at good
      exact good

/-- Compare the original frontiers through their saved points and finite cache-miss requests.

Each hit consumes the actual saved source point; misses are displayed in
order and owner or tag failures stop the finite comparison immediately. -/
@[expose] def protocol {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    Protocol Query (Reply leftSource rightSource) (Except Failure (Certified left right)) :=
  (certifiedWith (protocolHandler leftBank rightBank) id left right).map fun returned =>
    match returned with
    | .error impossible => nomatch impossible
    | .ok execution => execution.value

/-- Original source replies recover the original comparison through the finite cache protocol.

The proof uses the actual selected points and their original owners and tags.
It states the returned value; ordered trace agreement is a separate claim. -/
theorem protocol_original {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    ((protocol leftBank rightBank left right).run (originalReply leftSource rightSource)).value =
      .ok ⟨commonReadings left right, rfl⟩ := by
  let handler := protocolHandler leftBank rightBank
  let oracle := originalReply leftSource rightSource
  have good := certifiedWith_answer handler id left right oracle
    (fun point => answer leftBank rightBank (.inl point))
    (fun point => answer leftBank rightBank (.inr point))
    (answerPoint leftSource leftBank) (answerPoint rightSource rightBank)
    (fun point => protocolHandler_original leftBank rightBank (.inl point))
    (fun _ => rfl) (answerPoint_tag leftSource leftBank)
    (fun point => protocolHandler_original leftBank rightBank (.inr point))
    (fun _ => rfl) (answerPoint_tag rightSource rightBank)
  unfold protocol
  rw [Protocol.map_run_value]
  cases returned : ((certifiedWith handler id left right).run oracle).value with
  | error impossible => exact nomatch impossible
  | ok execution =>
      rw [returned] at good
      have value : execution.value = .ok ⟨commonReadings left right, rfl⟩ := Except.ok.inj good
      exact value

/-- Replay the finite cache protocol's original execution without issuing source requests again. -/
theorem protocol_replay {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    (protocol leftBank rightBank left right).replayExact
      ((protocol leftBank rightBank left right).run (originalReply leftSource rightSource)).trace =
        .ok (.ok ⟨commonReadings left right, rfl⟩) := by
  rw [(protocol leftBank rightBank left right).replayExact_run, protocol_original]

/-- Replies outside the actual cache-miss trace preserve the complete comparison and ordered trace. -/
theorem payload_erasure {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (leftBank : List (SourcePoint leftSource)) (rightBank : List (SourcePoint rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    {Payload : Type} (payload : Payload) (outside : Payload → Query → Reply leftSource rightSource) :
    (protocol leftBank rightBank left right).run (Boundary.Trace.overlay
      ((protocol leftBank rightBank left right).run (originalReply leftSource rightSource)).trace
      (outside payload)) =
        (protocol leftBank rightBank left right).run (originalReply leftSource rightSource) :=
  (protocol leftBank rightBank left right).annotation_erasure (originalReply leftSource rightSource)
    payload outside

end Purelib.Integration.SourceFrontier.Comparison.Observation.Cache

end
