module

public import Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation
public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache
import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache.Agreement
public import Purelib.CCL.Progressive.IntegrationPrograms
public import Purelib.Computation.Query.Program.Certified.Cache

open Purelib.Data.Rat (AccuracyRequest)
/-!
# Original polynomial runner and ordered path observations

The original policy compiler supplies indexed receipts retaining the actual
compiled partition. The same receipt supplies the model to the original
integration continuation and the selected compiled sample to the ordered
real and imaginary path observations.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation.Runner

open Purelib.Approximation
open Purelib.CCL.Progressive.IntegrationPrograms
open Purelib.CCL.Progressive.IntegrationReplay
open Purelib.Computation.Query
open Purelib.Data.Gaussian
open Purelib.Integration.Program.Gaussian.CCL
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation
open Purelib.Integration.Polynomial.Gaussian.Partition
open Purelib.Integration.SourceFrontier.Continuous

variable {source : Source.PolynomialPath} {policy : PartitionPolicy source}

set_option genInjectivity false in
/-- An actual compiled partition and its original policy-selected stage index. -/
structure StageReceipt (retained : Retained source policy) where
  /-- The original reported stage. -/ index : Nat
  /-- The actual compiled partition supplied to the original model continuation. -/ compiled :
    Compiled.CompiledPartition source
  /-- The compilation belongs to this retained policy at the reported index. -/ compiled_eq :
    compiled = retained.compiled index

/-- Construct the original compiled partition once at the requested index. -/
@[expose] def stageReply (retained : Retained source policy) (index : Nat) : StageReceipt retained :=
  ⟨index, retained.compiled index, rfl⟩

/-- The original cached-model program with its actual source-indexed partition receipts. -/
@[expose] def receiptSource (retained : Retained source policy) :
    Program.Certified.Source CachedModel (StageReceipt retained) where
  stage := retained.program.stage
  index := StageReceipt.index
  model := fun receipt => CachedModel.ofPartition receipt.compiled
  model_eq := fun receipt =>
    (congrArg CachedModel.ofPartition receipt.compiled_eq).trans (retained.stage_eq receipt.index).symm

/-- The original indexed receipts retain the same cached-program stage owner. -/
@[expose] def modelSource (retained : Retained source policy) :
    Receipt.Source retained.program (StageReceipt retained) := ⟨receiptSource retained, rfl⟩

set_option genInjectivity false in
/-- The original polynomial program request and saved ordered path states. -/
structure Input (source : Source.PolynomialPath) (policy : PartitionPolicy source) where
  /-- The original compiler and its shared stage-program closure. -/ retained : Retained source policy
  /-- The original positive integration request. -/ request : CertifiedProgram.Request
  /-- The number of requested original output bits. -/ count : Nat
  /-- The original saved real-coordinate path state. -/ real : RealState source
  /-- The original saved imaginary-coordinate path state. -/ imaginary : ImaginaryState source
  /-- The real-coordinate source request. -/ realRequest : AccuracyRequest
  /-- The imaginary-coordinate source request. -/ imaginaryRequest : AccuracyRequest
  /-- Previously returned compiled receipts from this exact retained program. -/ bank : List (StageReceipt retained)

variable (input : Input source policy)

/-- One original model query or one subsequent ordered path-source query. -/
abbrev Question := Sum Nat (Query source input.realRequest input.imaginaryRequest)

/-- One original compiled-stage receipt or an owner-specific ordered path reply. -/
abbrev Reply := Sum (StageReceipt input.retained) (Observation.Reply source)

/-- The original integration program with actual retained compiled-stage receipts. -/
abbrev ReceiptExecution := Replay.Observation.Receipt.Execution input.retained.program
  (modelSource input.retained) input.request input.count

/-- The original successful integration record and complete model transcript. -/
abbrev Recorded := Record.Recorded input.retained.program input.request input.count

/-- The complete returned model occurrence trace and its actual retained bank. -/
abbrev Completed := Program.Certified.Cache.Completed (receiptSource input.retained) input.bank
  (Basic.computation (control input.retained.program) input.request input.count)

/-- The actual bank and both ordered logs of original model acquisition. -/
abbrev ModelReadState := Receipt.Cache.ReadState (modelSource input.retained) input.bank
  (Question input) (Reply input)

/-- Recover the original runner record from the actual completed receipt execution. -/
@[expose] def completedRecord (completed : Completed input) (observation : Replay.Observation)
    (success : completed.execution.val.value = .ok observation) : Recorded input :=
  Replay.Observation.Receipt.record input.retained.program (modelSource input.retained)
    input.request input.count completed.execution observation success

/-- Recover the actual selected compiled partition from the completed receipt execution. -/
@[expose] def completedSelection (completed : Completed input) (observation : Replay.Observation)
    (success : completed.execution.val.value = .ok observation) : StageReceipt input.retained :=
  Replay.Observation.Receipt.selected input.retained.program (modelSource input.retained)
    input.request input.count completed.execution observation success

/-- The completed selection belongs to the original requested integration stage. -/
theorem completedSelection_index (completed : Completed input) (observation : Replay.Observation)
    (success : completed.execution.val.value = .ok observation) :
    (completedSelection input completed observation success).index =
      selectedIndex (control input.retained.program) input.request :=
  Replay.Observation.Receipt.selected_index input.retained.program (modelSource input.retained)
    input.request input.count completed.execution observation success

/-- The completed selection's model is the original record's actual selected model. -/
theorem completedSelection_model (completed : Completed input) (observation : Replay.Observation)
    (success : completed.execution.val.value = .ok observation) :
    CachedModel.ofPartition (completedSelection input completed observation success).compiled =
      (completedRecord input completed observation success).selectedExchange.reply :=
  Replay.Observation.Receipt.selected_model input.retained.program (modelSource input.retained)
    input.request input.count completed.execution observation success

set_option genInjectivity false in
/-- The first wrong operation, indexed-stage receipt, original runner error or path failure. -/
inductive Failure where
  /-- The original model request received a wrong operation or index, retaining its bank. -/ | modelFailure
      (failure : Program.Certified.Cache.Failure (receiptSource input.retained))
      (state : ModelReadState input)
      (bank_eq : Receipt.Cache.Invalid.bank (source := modelSource input.retained) failure = state.bank)
  /-- The original runner failed after returning the complete receipt execution and bank. -/ | runner
      (completed : Completed input) (failure : Purelib.Data.CCL.Transducer.Replay.Failure)
      (value_eq : completed.execution.val.value = .error failure)
  /-- A path query received a model reply after the retained original runner succeeded. -/ | pathOperation
      (completed : Completed input) (observation : Replay.Observation)
      (success : completed.execution.val.value = .ok observation)
      (question : Query source input.realRequest input.imaginaryRequest)
  /-- The original ordered path request returned its typed failure after the retained runner. -/ | path
      (completed : Completed input) (observation : Replay.Observation)
      (success : completed.execution.val.value = .ok observation)
      (failure : Observation.Failure source input.realRequest input.imaginaryRequest)

set_option genInjectivity false in
/-- The returned runner record, its actual selected partition receipt and both returned path states. -/
structure Result where
  /-- The actual original model transcript and successful observation. -/ recorded : Recorded input
  /-- The selected compiled partition taken from the actual first receipt. -/ selected : StageReceipt input.retained
  /-- The selected receipt belongs to the runner's actual selected stage. -/ selected_index :
    selected.index = selectedIndex (control input.retained.program) input.request
  /-- The receipt's compiled model is the model returned in the runner transcript. -/ selected_model :
    CachedModel.ofPartition selected.compiled = recorded.selectedExchange.reply
  /-- The actual updated bank of compiled-stage receipts. -/ bank : List (StageReceipt input.retained)
  /-- The original caller's bank remains the exact tail. -/ bank_retained : ∃ added, bank = added ++ input.bank
  /-- The actual returned real-coordinate path state. -/ real : RealState source
  /-- The actual returned imaginary-coordinate path state. -/ imaginary : ImaginaryState source

/-- Continue the same original runner from its actual returned bank and ordered path states. -/
@[expose] def Result.continuation {input : Input source policy} (result : Result input)
    (request : CertifiedProgram.Request) (count : Nat)
    (realRequest imaginaryRequest : AccuracyRequest) : Input source policy :=
  ⟨input.retained, request, count, result.real, result.imaginary, realRequest, imaginaryRequest, result.bank⟩

/-- The continued request uses the exact bank returned by its original execution. -/
theorem Result.continuation_bank (result : Result input) (request : CertifiedProgram.Request) (count : Nat)
    (realRequest imaginaryRequest : AccuracyRequest) :
    (result.continuation request count realRequest imaginaryRequest).bank = result.bank := rfl

/-- Answer each original model or ordered source query from its own retained owner. -/
@[expose] def originalReply : Question input → Reply input
  | .inl index => .inl (stageReply input.retained index)
  | .inr question => .inr (pathReply source input.realRequest input.imaginaryRequest question)

/-- Forward one actual model miss and retain its original question and returned receipt. -/
private def modelRecordedForward {OuterQuestion OuterReply Transport : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Transport (Reply input)))
    (index : Nat) : CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Transport
      (Option (StageReceipt input.retained)) :=
  CheckedRecording.map (fun reply => match reply with
    | .inl receipt => some receipt
    | .inr _ => none) (CheckedRecording.query forward (.inl index))

/-- Certify the actual finite model result and receipt bank without reacquiring either.

The complete model occurrence log includes hits and misses. The forwarded
log records only actual misses, while failures retain their returned read
state and the rejected receipt or operation. -/
def modelProgramUsing {OuterQuestion OuterReply Transport : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Transport (Reply input))) :
    Protocol OuterQuestion OuterReply
      (Except (Receipt.Cache.ReadFailure (modelSource input.retained) input.bank
        (Question input) (Reply input) Transport) (Completed input)) :=
  Protocol.map (fun result => by
    obtain ⟨outcome, valid⟩ := result
    cases outcome with
    | error failure => exact .error failure
    | ok pair =>
      obtain ⟨value, final⟩ := pair
      have correspondence := valid
      change value = _ ∧ _ at correspondence
      have traceEq := correspondence.2
      change final.occurrences.map _ = [] ++ _ at traceEq
      rw [List.nil_append] at traceEq
      have projection : Program.Certified.project (receiptSource input.retained)
          (⟨value, final.occurrences⟩ : Basic.Execution Nat (StageReceipt input.retained) _) =
          (Basic.computation (control input.retained.program) input.request input.count).run
            input.retained.program.stage :=
        Basic.Execution.ext correspondence.1 traceEq
      exact .ok ⟨⟨⟨value, final.occurrences⟩, projection,
        fun entry member => (final.occurrence_valid entry member).1⟩,
        final.bank, final.retained_bank, fun entry member => (final.occurrence_valid entry member).2⟩)
    (Receipt.Cache.computationUsingCertified (modelSource input.retained) (modelRecordedForward input forward)
      input.request input.count (Receipt.Cache.ReadState.start (modelSource input.retained) input.bank))

/-- Acquire original model requests with their actual cached receipt bank and complete transcript. -/
def modelProgram := modelProgramUsing input (Transport := Empty)
  (fun question => (Protocol.query question).map Except.ok)

/-- Forward an original path question, retaining the already returned runner record on failure. -/
private def pathHandler {OuterQuestion OuterReply Transport : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Transport (Reply input)))
    (completed : Completed input) (observation : Replay.Observation)
    (success : completed.execution.val.value = .ok observation)
    (question : Query source input.realRequest input.imaginaryRequest) :
    Protocol OuterQuestion OuterReply
      (Except (Sum Transport (Failure input)) (Observation.Reply source)) :=
  (forward (.inr question)).map fun returned => match returned with
    | .error invalid => .error (.inl invalid)
    | .ok (.inl _) => .error (.inr (.pathOperation completed observation success question))
    | .ok (.inr point) => .ok point

/-- Forward the ordered path through its actual replies after the retained model execution. -/
def pathProgram {OuterQuestion OuterReply Transport : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Transport (Reply input)))
    (completed : Completed input) (observation : Replay.Observation)
    (success : completed.execution.val.value = .ok observation) :=
  Observation.computationRecordedWith source input.real input.imaginary input.realRequest input.imaginaryRequest
    (pathHandler input forward completed observation success)

/-- Run the retained model construction and finite path through supplied checked replies.

The original model cache remains the source of its complete authenticated
receipt execution. The path uses the supplied original occurrence replies;
transport errors, model failures and path failures stop before later work. -/
@[expose] def computationUsing {OuterQuestion OuterReply Transport : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Transport (Reply input))) :
    Protocol OuterQuestion OuterReply (Except Transport (Except (Failure input) (Result input))) :=
  Protocol.bind (modelProgramUsing input forward) fun returned =>
    match returned with
    | .error (.transport invalid _) => .pure (.error invalid)
    | .error (.invalid invalid state same) => .pure (.ok (.error (.modelFailure invalid state same)))
    | .ok completed =>
      match success : completed.execution.val.value with
      | .error failure => .pure (.ok (.error (.runner completed failure success)))
      | .ok observation =>
        Protocol.map (fun pathResult => match pathResult with
          | .error (.inl invalid) => .error invalid
          | .error (.inr failure) => .ok (.error failure)
          | .ok pathExecution => match pathExecution.value with
            | .error failure => .ok (.error (.path completed observation success failure))
            | .ok (real, imaginary) =>
              .ok (.ok ⟨completedRecord input completed observation success,
                completedSelection input completed observation success,
                completedSelection_index input completed observation success,
                completedSelection_model input completed observation success,
                completed.bank, completed.retained, real, imaginary⟩))
          (pathProgram input forward completed observation success)

/-- Run original model acquisition and the selected compiled partition's ordered path observation.

The returned record retains the actual authenticated model transcript, selected
compilation, receipt bank and both returned coordinate states. -/
@[expose] def computation : Protocol (Question input) (Reply input) (Except (Failure input) (Result input)) :=
  Protocol.map (fun returned => match returned with
    | .error impossible => nomatch impossible
    | .ok result => result)
    (computationUsing input (Transport := Empty) (fun question =>
      (Protocol.query question).map Except.ok))

/-- The original selected integration reading is the actual returned partition's cached sample. -/
theorem Result.selected_sample (result : Result input) :
    result.recorded.observation.selected.sample = result.selected.compiled.sample := by
  have reading := congrArg (fun value : Reading => value.sample) result.recorded.preparedRequest_reading
  change result.recorded.selectedExchange.reply.sample = result.recorded.observation.selected.sample at reading
  have model := congrArg (fun cache : CachedModel => cache.sample) result.selected_model
  change result.selected.compiled.sample = result.recorded.selectedExchange.reply.sample at model
  exact reading.symm.trans model.symm

/-- The actual selected runner sample is bounded by the two returned path midpoint widths. -/
theorem Result.sample_midpoint_normSq_le (result : Result input) :
    Norm.Basic.normSq (result.recorded.observation.selected.sample - midpoint source result.real result.imaginary) ≤
      (((boundProcess source).bound result.real).width * (1 / 2)) ^ 2 +
      (((imaginaryBoundProcess source).bound result.imaginary).width * (1 / 2)) ^ 2 := by
  rw [result.selected_sample, result.selected.compiled.sample_eq]
  exact Cells.Continuous.sample_midpoint_normSq_le result.selected.compiled.cells result.real result.imaginary


/-! Compare two returned polynomial runners with the same original source. -/

/-- Original runner samples agree exactly for independently selected partitions of the same source. -/
theorem Result.selected_samples_eq {leftPolicy rightPolicy : PartitionPolicy source}
    {leftInput : Input source leftPolicy} {rightInput : Input source rightPolicy}
    (left : Result leftInput) (right : Result rightInput) :
    left.recorded.observation.selected.sample = right.recorded.observation.selected.sample :=
  left.selected_sample.trans (left.selected.compiled.sample_source.trans
    (right.selected.compiled.sample_source.symm.trans right.selected_sample.symm))

/-- Independently returned path midpoints satisfy the actual two-coordinate width budget.

The inputs may retain different partition policies and path histories. Both
compiled partitions come from their respective actual runner receipts, and
the four widths come from their actual returned coordinate states. -/
theorem Result.midpoints_normSq_le {leftPolicy rightPolicy : PartitionPolicy source}
    {leftInput : Input source leftPolicy} {rightInput : Input source rightPolicy}
    (left : Result leftInput) (right : Result rightInput) :
    Norm.Basic.normSq (midpoint source left.real left.imaginary - midpoint source right.real right.imaginary) ≤
      (((boundProcess source).bound left.real).width + ((boundProcess source).bound right.real).width) ^ 2 +
      (((imaginaryBoundProcess source).bound left.imaginary).width +
        ((imaginaryBoundProcess source).bound right.imaginary).width) ^ 2 :=
  Cells.Continuous.midpoints_normSq_le left.selected.compiled.cells right.selected.compiled.cells
    left.real right.real left.imaginary right.imaginary

/-- Matching original forwarding retains the same actual model receipts and bank. -/
private theorem modelProgramUsing_original {OuterQuestion OuterReply Transport : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Transport (Reply input)))
    (outer : OuterQuestion → OuterReply)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (originalReply input question)) :
    ∃ completed : Completed input,
      ((modelProgramUsing input forward).run outer).value = .ok completed ∧
      ((modelProgram input).run (originalReply input)).value = .ok completed := by
  let first := modelRecordedForward input forward
  let second := modelRecordedForward input (Transport := Empty)
    (fun question => (Protocol.query question).map Except.ok)
  let initial : ModelReadState input := Receipt.Cache.ReadState.start (modelSource input.retained) input.bank
  have paired : ∀ index (state : ModelReadState input), ∃ model next,
      ((Receipt.Cache.readRecordedUsing (modelSource input.retained) first index state).run outer).value =
        .ok (model, next) ∧
      ((Receipt.Cache.readRecordedUsing (modelSource input.retained) second index state).run
        (originalReply input)).value = .ok (model, next) := by
    intro index state
    apply Receipt.Cache.readRecordedUsing_run_pair (modelSource input.retained) first second
      outer (originalReply input) index state
    intro _
    refine ⟨stageReply input.retained index, [⟨.inl index, .inl (stageReply input.retained index)⟩], rfl, ?_, ?_⟩
    · dsimp only [first, modelRecordedForward]
      rw [CheckedRecording.map_run_value, CheckedRecording.query_run_value, agrees]
      rfl
    · rfl
  obtain ⟨value, final, actualRun, canonicalRun⟩ := Receipt.Cache.computationUsing_run_pair
    (control input.retained.program)
    (Receipt.Cache.readRecordedUsing (modelSource input.retained) first)
    (Receipt.Cache.readRecordedUsing (modelSource input.retained) second)
    outer (originalReply input) paired input.request input.count initial
  have valid := Receipt.Cache.computationUsing_run_corresponds (modelSource input.retained) first
    input.request input.count initial outer value final actualRun
  have actualCertified :
      ((Receipt.Cache.computationUsingCertified (modelSource input.retained) first
        input.request input.count initial).run outer).value = ⟨.ok (value, final), valid⟩ := by
    apply Subtype.ext
    exact (Receipt.Cache.computationUsingCertified_run_value (modelSource input.retained) first
      input.request input.count initial outer).trans actualRun
  have canonicalCertified :
      ((Receipt.Cache.computationUsingCertified (modelSource input.retained) second
        input.request input.count initial).run (originalReply input)).value = ⟨.ok (value, final), valid⟩ := by
    apply Subtype.ext
    exact (Receipt.Cache.computationUsingCertified_run_value (modelSource input.retained) second
      input.request input.count initial (originalReply input)).trans canonicalRun
  unfold modelProgram
  unfold modelProgramUsing
  rw [Protocol.map_run_value, Protocol.map_run_value, actualCertified, canonicalCertified]
  exact ⟨_, rfl, rfl⟩

/-- Forwarding the original replies preserves the complete returned runner result. -/
theorem computationUsing_original {OuterQuestion OuterReply Transport : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Transport (Reply input)))
    (outer : OuterQuestion → OuterReply)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (originalReply input question)) :
    ((computationUsing input forward).run outer).value =
      .ok ((computation input).run (originalReply input)).value := by
  obtain ⟨completed, actual, canonical⟩ := modelProgramUsing_original input forward outer agrees
  unfold computation
  rw [Protocol.map_run_value]
  unfold computationUsing
  have canonicalRun :
      ((modelProgramUsing input (Transport := Empty)
        (fun question => (Protocol.query question).map Except.ok)).run (originalReply input)).value =
          .ok completed := canonical
  rw [Protocol.bind_run_value, Protocol.bind_run_value, actual, canonicalRun]
  dsimp only
  split
  · rfl
  · unfold pathProgram
    rw [Protocol.map_run_value, Protocol.map_run_value]
    rw [Observation.computationRecordedWith_run source input.real input.imaginary
      input.realRequest input.imaginaryRequest (pathHandler input forward completed _ ‹_›) outer
      (pathReply source input.realRequest input.imaginaryRequest)
      (by intro question; unfold pathHandler; rw [Protocol.map_run_value, agrees]; rfl)]
    rw [Observation.computationRecordedWith_run source input.real input.imaginary
      input.realRequest input.imaginaryRequest _ (originalReply input)
      (pathReply source input.realRequest input.imaginaryRequest) (by intro; rfl)]
    generalize (Observation.computation source input.real input.imaginary input.realRequest
      input.imaginaryRequest).run (pathReply source input.realRequest input.imaginaryRequest) = execution
    cases execution with
    | mk result trace => cases result <;> rfl

/-- Records of the same original program, request and output count are identical. -/
private theorem recorded_unique (first second : Recorded input) : first = second := by
  have observation_eq : first.observation = second.observation :=
    Except.ok.inj (first.value_eq.symm.trans second.value_eq)
  have trace_eq : first.trace = second.trace := first.trace_eq.trans second.trace_eq.symm
  cases first with
  | mk firstObservation firstTrace firstValue firstTraceEq =>
    cases second with
    | mk secondObservation secondTrace secondValue secondTraceEq =>
      cases observation_eq
      cases trace_eq
      rfl

/-- Original replies return the original runner record and both original ordered path continuations. -/
theorem computation_original :
    ∃ result : Result input,
      ((computation input).run (originalReply input)).value = .ok result ∧
      result.recorded = Record.record input.retained.program input.request input.count ∧
      result.real = (boundProcess source).request input.real input.realRequest.tolerance input.realRequest.positive ∧
      result.imaginary = (imaginaryBoundProcess source).request input.imaginary
        input.imaginaryRequest.tolerance input.imaginaryRequest.positive := by
  let identityForward : Question input → Protocol (Question input) (Reply input) (Except Empty (Reply input)) :=
    fun question =>
    (Protocol.query question).map (Except.ok (ε := Empty))
  obtain ⟨completed, returned, _⟩ := modelProgramUsing_original input identityForward
    (originalReply input) (by intro; rfl)
  let original := Record.record input.retained.program input.request input.count
  have projectedValue : completed.execution.val.value = .ok original.observation :=
    (congrArg Basic.Execution.value completed.execution.property.1).trans original.value_eq
  have produced : ∃ result : Result input,
      ((computationUsing input identityForward).run (originalReply input)).value = .ok (.ok result) ∧
      result.recorded = original ∧
      result.real = (boundProcess source).request input.real input.realRequest.tolerance input.realRequest.positive ∧
      result.imaginary = (imaginaryBoundProcess source).request input.imaginary
        input.imaginaryRequest.tolerance input.imaginaryRequest.positive := by
    unfold computationUsing
    rw [Protocol.bind_run_value, returned]
    dsimp only
    split
    next failure failed =>
      have impossible : Except.error failure = Except.ok original.observation := failed.symm.trans projectedValue
      cases impossible
    next observation success =>
      rw [Protocol.map_run_value]
      unfold pathProgram
      rw [Observation.computationRecordedWith_run source input.real input.imaginary
        input.realRequest input.imaginaryRequest _ (originalReply input)
        (pathReply source input.realRequest input.imaginaryRequest) (by intro; rfl)]
      dsimp only
      rw [Observation.computation_original]
      refine ⟨_, rfl, ?_, rfl, rfl⟩
      exact recorded_unique input _ original
  obtain ⟨result, resultValue, fields⟩ := produced
  refine ⟨result, ?_, fields⟩
  unfold computation
  rw [Protocol.map_run_value, resultValue]

/-- Exact replay preserves the complete successful result or first typed failure. -/
theorem computation_replay (oracle : Question input → Reply input) :
    (computation input).replayExact ((computation input).run oracle).trace =
      .ok ((computation input).run oracle).value :=
  (computation input).replayExact_run oracle

/-- Changing replies outside the actual model-and-path trace preserves the complete execution. -/
theorem payload_erasure {Payload : Type} (oracle : Question input → Reply input) (payload : Payload)
    (outside : Payload → Question input → Reply input) :
    (computation input).run (Boundary.Trace.overlay
      ((computation input).run oracle).trace (outside payload)) = (computation input).run oracle :=
  (computation input).annotation_erasure oracle payload outside

end Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation.Runner

end
