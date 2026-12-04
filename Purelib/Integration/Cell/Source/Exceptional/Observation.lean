module
public import Purelib.Integration.Cell.Source.Exceptional
public import Purelib.Integration.Cell.Source.Exceptional.Producer
public import Purelib.Integration.Cell.Source.Observation
public import Purelib.Integration.Cell.Source.Observation.Continuation

/-!
# Observing finite exceptional-source construction

The original exception list, magnitude, regular modulus and finite preparation
are fixed inputs. Ordered interval-start replies construct the original marked
or regular ranges and the complete exceptional-source result.
-/

public section

namespace Purelib.Integration.SourceFrontier.Exceptional.Observation

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration.SourceFrontier.Observation

/-- The original marked-or-regular range for a retained exceptional preparation. -/
@[expose] def range {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Exceptional.Modulus source} (prepared : Preparation modulus) :
    SourcePoint source → Purelib.Data.Rat.Interval :=
  readingRange modulus prepared.variation prepared.variationPositive.le

/-- Assemble the exceptional result from the actual returned source frontier. -/
@[expose] def assemble {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Exceptional.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint
      source))
    (frontier : SourceFrontier.Observation.CertifiedFrontier prepared.partition (range prepared) prepared.rangeValid
      cached) :
    Result modulus := by
  have same : frontier.val = prepared.frontier := frontier.property.trans (prepared.frontierCached_eq cached)
  exact ⟨prepared, frontier.val, same, same.symm ▸ prepared.frontier_width_lt⟩

/-- The returned frontier assembles to the actual original cached exceptional result. -/
theorem assemble_eq {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (frontier : SourceFrontier.Observation.CertifiedFrontier (Preparation.prepare modulus request).partition
      (range (Preparation.prepare modulus request)) (Preparation.prepare modulus request).rangeValid cached) :
    assemble (Preparation.prepare modulus request) cached frontier = buildCached modulus cached request := by
  cases frontier with
  | mk frontier equal =>
    cases equal
    rfl

/-- A complete exceptional result certified as the original cache-aware producer output. -/
abbrev CertifiedResult {source : Fraction.Rational → Fraction.Rational} (modulus : Rational.Exceptional.Modulus
  source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest) :=
  {result : Result modulus // result = buildCached modulus cached request}

/-- Observe one retained exceptional preparation and assemble its original certified result. -/
@[expose] def computationPrepared {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) (prepared : Preparation modulus)
    (same : prepared = Preparation.prepare modulus request) :
    Protocol (SourceFrontier.Observation.Entry prepared.partition) (SourcePoint source)
      (Except (SourceFrontier.Observation.InvalidTag prepared.partition) (CertifiedResult modulus cached request)) :=
  (SourceFrontier.Observation.computation prepared.partition (range prepared) prepared.rangeValid cached).map fun
    result =>
    result.map fun frontier => ⟨assemble prepared cached frontier, by
      cases same
      exact assemble_eq modulus cached request frontier⟩

/-- Observe the original exceptional preparation and assemble its complete result from returned source points. -/
@[expose] def computation {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (SourceFrontier.Observation.Entry prepared.partition) (SourcePoint source)
      (Except (SourceFrontier.Observation.InvalidTag prepared.partition) (CertifiedResult modulus cached request)) :=
  computationPrepared modulus cached request (Preparation.prepare modulus request) rfl

/-- Forward a retained preparation through actual checked source requests.

The successful result retains the complete inner source execution. Transport
failure stops the traversal and remains distinct from an invalid source tag. -/
@[expose] def computationRecordedPreparedWith {OuterQuery OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational} (modulus : Rational.Exceptional.Modulus source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest) (prepared : Preparation modulus)
    (same : prepared = Preparation.prepare modulus request)
    (forward : SourceFrontier.Observation.Entry prepared.partition →
      Protocol OuterQuery OuterReply (Except Transport (SourcePoint source))) :
    CheckedRecording OuterQuery OuterReply (SourceFrontier.Observation.Entry prepared.partition)
      (SourcePoint source) Transport
      (Except (SourceFrontier.Observation.InvalidTag prepared.partition) (CertifiedResult modulus cached request)) :=
  CheckedRecording.map (fun result => result.map fun frontier =>
    ⟨assemble prepared cached frontier, by
      cases same
      exact assemble_eq modulus cached request frontier⟩)
    (SourceFrontier.Observation.computationRecordedWith prepared.partition
      (range prepared) prepared.rangeValid cached forward)

/-- Forward the original selected preparation while retaining both execution traces. -/
@[expose] def computationRecordedWith {OuterQuery OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational} (modulus : Rational.Exceptional.Modulus source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (forward : SourceFrontier.Observation.Entry (Preparation.prepare modulus request).partition →
      Protocol OuterQuery OuterReply (Except Transport (SourcePoint source))) :=
  computationRecordedPreparedWith modulus cached request (Preparation.prepare modulus request) rfl forward

/-- Correct checked replies preserve the full original inner construction execution. -/
theorem computationRecordedWith_agreement {OuterQuery OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational} (modulus : Rational.Exceptional.Modulus source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (forward : SourceFrontier.Observation.Entry (Preparation.prepare modulus request).partition →
      Protocol OuterQuery OuterReply (Except Transport (SourcePoint source)))
    (outer : OuterQuery → OuterReply)
    (inner : SourceFrontier.Observation.Entry (Preparation.prepare modulus request).partition → SourcePoint source)
    (same : ∀ entry, ((forward entry).run outer).value = .ok (inner entry)) :
    ((computationRecordedWith modulus cached request forward).run outer).value =
      .ok ((computation modulus cached request).run inner) := by
  unfold computationRecordedWith computationRecordedPreparedWith computation computationPrepared
  apply CheckedRecording.map_run_agreement
  exact SourceFrontier.Observation.computationRecordedWith_agreement _ _ _ _ forward outer inner same

/-- Original-source execution returns the complete actual cached exceptional result. -/
theorem computation_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((computation modulus cached request).run (SourceFrontier.Observation.originalReply source
      prepared.partition)).value =
      .ok ⟨buildCached modulus cached request, rfl⟩ := by
  let prepared := Preparation.prepare modulus request
  change ((computation modulus cached request).run
    (SourceFrontier.Observation.originalReply source prepared.partition)).value = _
  unfold computation computationPrepared
  rewrite [Protocol.map_run_value]
  erw [SourceFrontier.Observation.computation_original prepared.partition
    (range prepared) prepared.rangeValid cached]
  apply congrArg Except.ok
  apply Subtype.ext
  exact assemble_eq modulus cached request _

/-- Exact replay recovers the original exceptional result without repeating source requests. -/
theorem computation_replay {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let program := computation modulus cached request
    program.replayExact (program.run (SourceFrontier.Observation.originalReply source
      prepared.partition)).trace =
      .ok (.ok ⟨buildCached modulus cached request, rfl⟩) := by
  let prepared := Preparation.prepare modulus request
  let program := computation modulus cached request
  change program.replayExact
    (program.run (SourceFrontier.Observation.originalReply source prepared.partition)).trace = _
  rw [program.replayExact_run, computation_original]

/-- Replies outside the executed exceptional-source trace preserve the complete result and ordered trace. -/
theorem payload_erasure {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    {Payload : Type} (payload : Payload)
    (outside : Payload → SourceFrontier.Observation.Entry (Preparation.prepare modulus request).partition →
      SourcePoint source) :
    let prepared := Preparation.prepare modulus request
    let program := computation modulus cached request
    program.run (Boundary.Trace.overlay
      (program.run (SourceFrontier.Observation.originalReply source prepared.partition)).trace (outside
        payload)) =
      program.run (SourceFrontier.Observation.originalReply source prepared.partition) :=
  (computation modulus cached request).annotation_erasure
    (SourceFrontier.Observation.originalReply source (Preparation.prepare modulus request).partition) payload outside

/-- Run a retained preparation in the enclosing persistent request's query domain. -/
@[expose] def historyFreshPrepared {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) (prepared : Preparation modulus)
    (same : prepared = Preparation.prepare modulus request) :
    Protocol (Continuation.Query prepared.partition) (SourcePoint source)
      (Except (SourceFrontier.Observation.InvalidTag prepared.partition) (CertifiedResult modulus cached request)) :=
  Protocol.map (fun result => match result with
    | .error impossible => nomatch impossible
    | .ok execution => execution.value)
    (computationRecordedPreparedWith modulus cached request prepared same
      (fun entry => (Protocol.query (Sum.inl entry : Continuation.Query prepared.partition)).map
        (Except.ok (ε := Empty))))

/-- The original source preserves the selected prepared result in the enclosing query domain. -/
theorem historyFresh_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    ((historyFreshPrepared modulus cached request (Preparation.prepare modulus request) rfl).run
      (Continuation.originalReplyAll (Preparation.prepare modulus request).partition)).value =
      .ok ⟨buildCached modulus cached request, rfl⟩ := by
  unfold historyFreshPrepared
  rw [Protocol.map_run_value]
  have same := computationRecordedWith_agreement modulus cached request
    (fun entry => (Protocol.query (.inl entry)).map (Except.ok (ε := Empty)))
    (Continuation.originalReplyAll (Preparation.prepare modulus request).partition)
    (SourceFrontier.Observation.originalReply source (Preparation.prepare modulus request).partition)
    (fun _ => rfl)
  unfold computationRecordedWith at same
  rw [same]
  exact computation_original modulus cached request

/-- Observe one public persistent request from its actual exceptional-source history. -/
@[expose] def historyComputation {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Continuation.Query prepared.partition) (SourcePoint source)
      (Except (Continuation.Failure prepared.partition) (producer modulus).integrationProcess.State) := by
  if accurate : (integralBound state.1.cells).width < request.tolerance then
    exact .pure (.ok ⟨state.1, RefiningController.History.next state.2 (.reused request accurate)⟩)
  else
    let prepared := Preparation.prepare modulus request
    let cached := (producer modulus).retainedReadings state.2
    let effective := Producer.effectiveBank state.1 cached
    exact Continuation.historyRefiningPrepared prepared.partition (producer modulus) state request
      cached rfl effective rfl (historyFreshPrepared modulus effective request prepared rfl)

/-- The shared-preparation history is the original composed history on every branch. -/
theorem historyComputation_eq {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    historyComputation modulus state request =
      Continuation.historyComputation (Preparation.prepare modulus request).partition (producer modulus) state request
        (historyFreshPrepared modulus (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2))
          request (Preparation.prepare modulus request) rfl) := by
  refine Eq.trans ?_ (Continuation.historyComputation_eq
    (Preparation.prepare modulus request).partition (producer modulus) state request
    (historyFreshPrepared modulus (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2))
      request (Preparation.prepare modulus request) rfl)).symm
  unfold historyComputation
  by_cases accurate : (integralBound state.1.cells).width < request.tolerance
  · rw [dite_eq_left accurate]
    unfold Continuation.computation
    rw [dite_eq_left accurate]
    rfl
  · rw [dite_eq_right accurate]
    unfold Continuation.historyRefiningPrepared Continuation.computation
    rw [dite_eq_right accurate]
    rfl

/-- Original source execution returns the complete next public persistent history state. -/
theorem historyComputation_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((historyComputation modulus state request).run (Continuation.originalReplyAll prepared.partition)).value =
      .ok ((producer modulus).integrationProcess.request state request.tolerance request.positive) := by
  rw [historyComputation_eq]
  exact Continuation.historyComputation_original (Preparation.prepare modulus request).partition (producer modulus)
    state
    request
    (historyFreshPrepared modulus (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request
      (Preparation.prepare modulus request) rfl)
    (historyFresh_original modulus (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2))
      request)

/-- Exact replay recovers the complete public persistent state without repeating displayed source requests. -/
theorem historyComputation_replay {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let program := historyComputation modulus state request
    program.replayExact (program.run (Continuation.originalReplyAll prepared.partition)).trace =
      .ok (.ok ((producer modulus).integrationProcess.request state request.tolerance request.positive)) := by
  rw [historyComputation_eq]
  exact Continuation.historyComputation_replay (Preparation.prepare modulus request).partition (producer modulus) state
    request
    (historyFreshPrepared modulus (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request
      (Preparation.prepare modulus request) rfl)
    (historyFresh_original modulus (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2))
      request)

/-- Replies outside the actual public request trace preserve its complete state and ordered trace. -/
theorem historyComputation_payload_erasure {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Exceptional.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    {Payload : Type} (payload : Payload)
    (outside : Payload → Continuation.Query (Preparation.prepare modulus request).partition → SourcePoint source) :
    let prepared := Preparation.prepare modulus request
    let program := historyComputation modulus state request
    program.run (Boundary.Trace.overlay
      (program.run (Continuation.originalReplyAll prepared.partition)).trace (outside payload)) =
      program.run (Continuation.originalReplyAll prepared.partition) :=
  (historyComputation modulus state request).annotation_erasure
    (Continuation.originalReplyAll (Preparation.prepare modulus request).partition) payload outside

end Purelib.Integration.SourceFrontier.Exceptional.Observation

end
