module

public import Purelib.Integration.Exponential.Program.Source.Observation.Runner.Saved
public import Purelib.Integration.Exponential.Equivalence.Existing
public import Purelib.Integration.Cell.Source.Comparison.Observation.Cache
public import Purelib.Computation.Query.Program.Certified.Cache

/-!
# Original exponential runner and source comparison in one observation

The original integration model-query program runs through proof-bearing model
receipts. Its actual returned model log constructs the existing successful
runner record without re-executing the runner. The selected cached model in
that record is then used by the two-stage source comparison, whose source
requests follow the runner's model requests in the same displayed trace.
-/

public section

namespace Purelib.Integration.Exponential.Program.Source.Observation.Runner.Full

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Exponential
open Purelib.CCL.Progressive
open Purelib.CCL.Progressive.IntegrationReplay
open Purelib.Computation.Query
open Purelib.Data.Nat.Schedule
open Purelib.Data.Rat
open Purelib.Integration.Exponential
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Program.Gaussian.CCL
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation
open Purelib.Integration.SourceFrontier
open Purelib.Integration.SourceFrontier.Comparison.Observation
open Purelib.Integration.SourceFrontier.Continuous
open Purelib.Integration.SourceFrontier.Continuous.Observation

set_option genInjectivity false in
/-- An original retained exponential runner request and one independent comparison-stage request. -/
structure Input (policy rightPolicy : Geometry.Policy) (schedule rightSchedule : PositiveStride)
    (extraDepth rightExtra : Nat) where
  /-- The exact original runner's shared selection and model caches. -/ retained :
    Program.Retained policy schedule extraDepth
  /-- Actual model receipts retained from earlier requests on this same original program. -/
  bank : List (Model.Receipt retained)
  /-- The original positive integration observation request. -/ request : CertifiedProgram.Request
  /-- The requested finite output prefix length. -/ count : Nat
  /-- The positive source-enclosure request for the selected runner stage. -/ accuracy : AccuracyRequest
  /-- The independent original comparison-stage request and its own caches. -/ right :
    StageComparison.Request rightPolicy rightSchedule rightExtra
  /-- Earlier source comparisons on the same original program and right stage. -/ saved :
    List (Runner.Saved retained right)

namespace Input

/-- The original runner's selected stage index before its model query is answered. -/
@[expose] def selectedIndex {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat} (input : Input policy rightPolicy schedule rightSchedule extraDepth rightExtra) :
    Nat :=
  IntegrationReplay.selectedIndex (control input.retained.program) input.request

/-- Model receipt selection starts with the supplied bank and then reuses missing saved-stage receipts. -/
@[expose] def receiptBank {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat} (input : Input policy rightPolicy schedule rightSchedule extraDepth rightExtra) :=
  Runner.Saved.mergeReceipts input.bank input.saved

/-- The supplied bank retains its exact precedence in the effective receipt bank. -/
theorem receiptBank_prefix {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat} (input : Input policy rightPolicy schedule rightSchedule extraDepth rightExtra) :
    ∃ added, input.receiptBank = input.bank ++ added :=
  Runner.Saved.mergeReceipts_prefix input.saved input.bank

/-- Each supplied saved source comparison contributes its original model receipt to the effective bank. -/
theorem receiptBank_contains_saved {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat} (input : Input policy rightPolicy schedule rightSchedule extraDepth rightExtra)
    (saved : Runner.Saved input.retained input.right) (member : saved ∈ input.saved) :
    saved.receipt ∈ input.receiptBank :=
  Runner.Saved.mergeReceipts_contains input.saved input.bank saved member

/-- Every supplied saved comparison produces an actual model-cache hit at its original stage. -/
theorem receiptBank_finds_saved {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat} (input : Input policy rightPolicy schedule rightSchedule extraDepth rightExtra)
    (saved : Runner.Saved input.retained input.right) (member : saved ∈ input.saved) :
    ∃ found, Program.Certified.Cache.find (Model.receiptSource input.retained) saved.receipt.index input.receiptBank =
      some found :=
  Program.Certified.Cache.find_of_member (Model.receiptSource input.retained) saved.receipt.index input.receiptBank
    saved.receipt (input.receiptBank_contains_saved saved member) rfl

end Input

variable {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride} {extraDepth rightExtra : Nat}
variable (input : Input policy rightPolicy schedule rightSchedule extraDepth rightExtra)

/-- The actual selected receipt, certified against the original selected query. -/
abbrev Selected := {receipt : Model.Receipt input.retained //
  receipt = Model.originalReply input.retained input.selectedIndex}

/-- The source request consumes the exact selection and model carried by the receipt. -/
@[expose] def selectedRequest (selected : Selected input) :=
  StageComparison.Request.withSelected input.retained selected.val.index selected.val.selection
    selected.val.selection_eq selected.val.model selected.val.model_eq input.accuracy

/-- The source request keeps the selection returned by the original model query. -/
theorem selectedRequest_selection (selected : Selected input) :
    (selectedRequest input selected).selection = selected.val.selection := rfl

/-- The source request keeps the model returned by the same original query. -/
theorem selectedRequest_stage (selected : Selected input) :
    (selectedRequest input selected).stage = selected.val.model := rfl

/-- The returned model is the snapshot of the same returned selection and geometry. -/
theorem selected_model_eq_snapshot (selected : Selected input) :
    selected.val.model = selected.val.selection.snapshot extraDepth :=
  selected.val.model_eq.trans ((input.retained.stage_eq selected.val.index).trans
    (congrArg (fun selection => selection.snapshot extraDepth) selected.val.selection_eq).symm)

/-- Every certified selected receipt is the same original indexed receipt. -/
instance : DecidableEq (Selected input) := by
  intro first second
  exact isTrue (Subtype.ext (first.property.trans second.property.symm))

set_option genInjectivity false in
/-- One original fresh-stage, saved-frontier or common-comparison source request. -/
inductive SourceOperation (selected : Selected input) where
  /-- A fresh original stage or its common comparison. -/ | fresh
      (question : StageComparison.Question (selectedRequest input selected) input.right)
  /-- A saved left-frontier continuation request. -/ | refine
      (question : Continuation.Query (selectedPreparation selected.val.selection input.accuracy))
  /-- A common-point request for the two retained source owners. -/ | common
      (question : Comparison.Observation.Query)
  deriving @[expose] DecidableEq

/-- Source questions carry the actual selected receipt that owns their source. -/
abbrev SourceQuestion := Σ selected : Selected input, SourceOperation input selected

/-- Source questions compare their original operation after identifying the certified receipt. -/
instance : DecidableEq (SourceQuestion input) := by
  intro first second
  cases first with
  | mk firstSelected firstQuestion =>
    cases second with
    | mk secondSelected secondQuestion =>
      have same : firstSelected = secondSelected :=
        Subtype.ext (firstSelected.property.trans secondSelected.property.symm)
      cases same
      by_cases equal : firstQuestion = secondQuestion
      · cases equal
        exact isTrue rfl
      · exact isFalse (fun equal' => equal (by cases equal'; rfl))

/-- The original model request or one source question carrying its actual selected receipt. -/
abbrev Question := Sum Nat (SourceQuestion input)

/-- Executable equality distinguishes model and source requests and compares their original occurrences. -/
instance : DecidableEq (Question input) := by
  intro first second
  cases first with
  | inl first =>
    cases second with
    | inl second =>
      by_cases same : first = second
      · cases same
        exact isTrue rfl
      · exact isFalse (fun equal => same (by cases equal; rfl))
    | inr second => exact isFalse (fun equal => by cases equal)
  | inr first =>
    cases second with
    | inl second => exact isFalse (fun equal => by cases equal)
    | inr second =>
      by_cases same : first = second
      · cases same
        exact isTrue rfl
      · exact isFalse (fun equal => same (by cases equal; rfl))

set_option genInjectivity false in
/-- A fresh-stage, saved-frontier or common-comparison reply with its original owner. -/
inductive SourceResponse (selected : Selected input) where
  /-- The original two-stage source reply. -/ | fresh
      (reply : StageComparison.Reply (selectedRequest input selected) input.right)
  /-- A saved left-frontier source reply. -/ | refine
      (point : SourcePoint (selectedRequest input selected).source)
  /-- A common-point reply from its original left or right source. -/ | common
      (reply : Comparison.Observation.Reply (selectedRequest input selected).source input.right.source)

/-- A source reply retains the actual selected receipt and its dependent source owner. -/
abbrev SourceReply := Σ selected : Selected input, SourceResponse input selected

/-- A model receipt or source reply retains its actual original operation and owner. -/
abbrev Reply := Sum (Model.Receipt input.retained) (SourceReply input)

/-- The original model execution with its exact retained-program certificate. -/
abbrev ModelExecution := Receipt.Cache.Certified (Model.modelSource input.retained)
  (Replay.Observation.Basic.computation (control input.retained.program) input.request input.count)

/-- A model observation together with the actual receipt bank and ordered exchanges. -/
abbrev ModelReadState :=
  Receipt.Cache.ReadState (Model.modelSource input.retained) input.receiptBank (Question input) (Reply input)

set_option genInjectivity false in
/-- The certified model execution and the read state that actually produced it.

The trace equality binds the projected execution to the same ordered receipt
occurrences whose state retains the updated bank and forwarded exchanges. -/
structure CertifiedModelRead where
  /-- The complete original model execution from the actual observation. -/ execution : ModelExecution input
  /-- The returned receipt bank, occurrences and forwarded exchanges. -/ state : ModelReadState input
  /-- The certified model trace is the projection of these actual receipt occurrences. -/ trace_eq :
    execution.val.trace = state.occurrences.map (fun entry => ⟨entry.query, entry.reply.model⟩)

/-- The completed model acquisition retains its actual finite read state. -/
abbrev CachedExecution := CertifiedModelRead input

/-- The original bank returned by the completed finite acquisition. -/
@[expose] def CertifiedModelRead.bank (read : CertifiedModelRead input) := read.state.bank

/-- A successful certified model read has an actual first receipt occurrence. -/
theorem CertifiedModelRead.occurrences_nonempty (read : CertifiedModelRead input)
    (observation : Replay.Observation) (success : read.execution.val.value = .ok observation) :
    read.state.occurrences ≠ [] := by
  intro empty
  let recorded := Receipt.Cache.recorded (Model.modelSource input.retained) input.request input.count
    read.execution observation success
  apply recorded.trace_nonempty
  change read.execution.val.trace = []
  rw [read.trace_eq, empty]
  rfl

/-- Read the actual first receipt from a successful certified model execution. -/
@[expose] def CertifiedModelRead.firstReceipt (read : CertifiedModelRead input)
    (observation : Replay.Observation) (success : read.execution.val.value = .ok observation) :
    Model.Receipt input.retained :=
  (read.state.occurrences.head (read.occurrences_nonempty input observation success)).reply

/-- Equal nonempty occurrence lists have the same first occurrence. -/
private theorem occurrence_head_eq {α : Type} (left right : List α) (same : left = right)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ []) :
    left.head leftNonempty = right.head rightNonempty := by
  cases same
  rfl

/-- The actual first receipt supplies the selected model in the original runner record. -/
theorem CertifiedModelRead.firstReceipt_model (read : CertifiedModelRead input)
    (observation : Replay.Observation) (success : read.execution.val.value = .ok observation) :
    (read.firstReceipt input observation success).model =
      ((Receipt.Cache.recorded (Model.modelSource input.retained) input.request input.count read.execution
        observation success).selectedExchange).reply := by
  let recorded := Receipt.Cache.recorded (Model.modelSource input.retained) input.request input.count
    read.execution observation success
  let values := read.state.occurrences
  let nonempty := read.occurrences_nonempty input observation success
  have mapped : values.map (fun entry => (⟨entry.query, entry.reply.model⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) ≠ [] := by
    intro empty
    apply recorded.trace_nonempty
    change read.execution.val.trace = []
    rw [read.trace_eq]
    exact empty
  have first := Receipt.map_head (fun entry : Basic.Exchange Nat (Model.Receipt input.retained) =>
    (⟨entry.query, entry.reply.model⟩ : Basic.Exchange Nat Cached.Basic.CachedModel)) values nonempty mapped
  have selected : recorded.selectedExchange =
      (values.map (fun entry => (⟨entry.query, entry.reply.model⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel))).head mapped := by
    exact occurrence_head_eq _ _ read.trace_eq _ _
  exact (congrArg Basic.Exchange.reply (selected.trans first)).symm

/-- The actual first receipt carries the original selected stage index. -/
theorem CertifiedModelRead.firstReceipt_index (read : CertifiedModelRead input)
    (observation : Replay.Observation) (success : read.execution.val.value = .ok observation) :
    (read.firstReceipt input observation success).index = input.selectedIndex := by
  let recorded := Receipt.Cache.recorded (Model.modelSource input.retained) input.request input.count
    read.execution observation success
  let values := read.state.occurrences
  let nonempty := read.occurrences_nonempty input observation success
  have mapped : values.map (fun entry => (⟨entry.query, entry.reply.model⟩ :
      Basic.Exchange Nat Cached.Basic.CachedModel)) ≠ [] := by
    intro empty
    apply recorded.trace_nonempty
    change read.execution.val.trace = []
    rw [read.trace_eq]
    exact empty
  have first := Receipt.map_head (fun entry : Basic.Exchange Nat (Model.Receipt input.retained) =>
    (⟨entry.query, entry.reply.model⟩ : Basic.Exchange Nat Cached.Basic.CachedModel)) values nonempty mapped
  have selected : recorded.selectedExchange =
      (values.map (fun entry => (⟨entry.query, entry.reply.model⟩ :
        Basic.Exchange Nat Cached.Basic.CachedModel))).head mapped := by
    exact occurrence_head_eq _ _ read.trace_eq _ _
  have query := (congrArg Basic.Exchange.query (selected.trans first)).symm.trans
    (congrArg Basic.Exchange.query recorded.selectedExchange_eq)
  exact (read.state.occurrence_valid (values.head nonempty) (Receipt.head_mem values nonempty)).1.trans query

/-- Retain the actual first receipt as the selected original-stage owner. -/
@[expose] def CertifiedModelRead.selected (read : CertifiedModelRead input)
    (observation : Replay.Observation) (success : read.execution.val.value = .ok observation) : Selected input :=
  ⟨read.firstReceipt input observation success,
    Model.Receipt.eq_of_index _ _ (read.firstReceipt_index input observation success)⟩

/-- The original successful runner record indexed by its exact retained program. -/
abbrev Recorded := Record.Recorded input.retained.program input.request input.count

set_option genInjectivity false in
/-- The first invalid operation or actual original runner failure in the combined construction. -/
inductive Failure where
  /-- A model miss received a wrong operation or a receipt for another original index. -/ | model
      (invalid : Program.Certified.Cache.Failure (Model.receiptSource input.retained))
  /-- The runner failed after the actual completed receipt execution and its updated bank. -/ | runner
      (execution : CachedExecution input) (failure : Data.CCL.Transducer.Replay.Failure)
      (value_eq : execution.execution.val.value = .error failure)
  /-- A source request received a model receipt after the runner succeeded. -/ | sourceOperation
      (execution : CachedExecution input) (recorded : Recorded input) (requested : SourceQuestion input)
  /-- The fresh original stage comparison failed at its actual selected receipt. -/ | source
      (execution : CachedExecution input) (recorded : Recorded input) (selected : Selected input)
      (invalid : StageComparison.Failure (selectedRequest input selected) input.right)
  /-- Comparing a new left stage with the saved right frontier rejected a source reply. -/ | changedCommon
      (execution : CachedExecution input) (recorded : Recorded input) (saved : Runner.Saved input.retained input.right)
      (selected : Selected input) (stage : Source.Result policy schedule extraDepth selected.val.index input.accuracy)
      (invalid : Comparison.Observation.Failure)
  /-- A continued left frontier rejected an actual source reply. -/ | refine
      (execution : CachedExecution input) (recorded : Recorded input) (saved : Runner.Saved input.retained input.right)
      (invalid : Continuation.Failure (selectedPreparation saved.receipt.selection input.accuracy))
  /-- Common comparison rejected an actual source reply after the retained left continuation. -/ | common
      (execution : CachedExecution input) (recorded : Recorded input) (saved : Runner.Saved input.retained input.right)
      (step : Producer.Continuation (producer (Horner.Real.finiteModulus saved.receipt.selection.depth)) saved.left)
      (invalid : Comparison.Observation.Failure)

set_option genInjectivity false in
/-- The actual runner record and selected receipt from one completed model acquisition. -/
structure Chosen where
  /-- The complete logical receipt execution and actual updated bank. -/ completed : CachedExecution input
  /-- The exact runner observation and returned ordered model-query log. -/ recorded : Recorded input
  /-- The receipt execution returned this same original observation. -/ receipt_value :
    completed.execution.val.value = .ok recorded.observation
  /-- The actual selected receipt retained from the model execution. -/ selected : Selected input
  /-- The selected receipt is the actual first returned receipt in the completed execution. -/ selected_receipt :
    selected.val = completed.firstReceipt input recorded.observation receipt_value
  /-- Its model is the same first model returned in the original runner record. -/ selected_model :
    selected.val.model = recorded.selectedExchange.reply

/-- A certified continuation of the exact saved left frontier for this request. -/
abbrev SavedStep (saved : Runner.Saved input.retained input.right) :=
  Continuation.CertifiedStep (Horner.Real.finiteModulus saved.receipt.selection.depth)
    saved.left saved.leftBank input.accuracy

set_option genInjectivity false in
/-- The actual fresh comparison, reused saved comparison or certified saved-frontier refinement. -/
inductive SourceProgress (chosen : Chosen input) : Runner.Saved input.retained input.right → Type where
  /-- Both original stage constructions supplied this actual common comparison. -/ | fresh
      (comparison : StageComparison.Compared (selectedRequest input chosen.selected) input.right) :
      SourceProgress chosen
        (Runner.Saved.ofCompared input.retained chosen.selected.val input.accuracy input.right comparison)
  /-- A new left stage was compared against the actual retained right frontier and bank. -/ | changed
      (saved : Runner.Saved input.retained input.right) (present : saved ∈ input.saved)
      (different : saved.receipt.index ≠ chosen.selected.val.index)
      (stage : Source.Result policy schedule extraDepth chosen.selected.val.index input.accuracy)
      (common : Comparison.Observation.Certified
        (StageComparison.retainedFrontier (selectedRequest input chosen.selected) stage) saved.rightFrontier) :
      SourceProgress chosen (saved.afterStage chosen.selected.val input.accuracy stage common)
  /-- The supplied saved comparison was already adequate for this request. -/ | reused
      (saved : Runner.Saved input.retained input.right) (present : saved ∈ input.saved)
      (same : saved.receipt = chosen.selected.val)
      (adequate : (integralBound saved.left.cells).width < input.accuracy.tolerance) : SourceProgress chosen saved
  /-- The supplied saved frontier and point bank produced this actual refined comparison. -/ | refined
      (saved : Runner.Saved input.retained input.right) (present : saved ∈ input.saved)
      (same : saved.receipt = chosen.selected.val) (step : SavedStep input saved)
      (common : Comparison.Observation.Certified step.val.frontier saved.rightFrontier) :
      SourceProgress chosen (saved.afterContinuation step.val common)

/-- Detect whether this branch returned an already retained saved comparison. -/
@[expose] def SourceProgress.reuses (chosen : Chosen input) :
    {comparison : Runner.Saved input.retained input.right} → SourceProgress input chosen comparison → Bool
  | _, .reused _ _ _ _ => true
  | _, _ => false

set_option genInjectivity false in
/-- The actual runner, selected receipt, retained source frontiers and common comparison. -/
structure Result extends Chosen input where
  /-- The actual retained source frontiers, banks and common comparison. -/ comparison :
    Runner.Saved input.retained input.right
  /-- The actual fresh, reuse or refinement branch that produced the retained comparison. -/ progress :
    SourceProgress input toChosen comparison
  /-- Its original receipt belongs to the same selected stage as the returned model receipt. -/ comparison_receipt :
    comparison.receipt = selected.val
  /-- The actual left frontier meets this request's accuracy. -/ accurate :
    (integralBound comparison.left.cells).width < input.accuracy.tolerance

/-- Each displayed model or source question is answered from its exact returned owner. -/
@[expose] def originalReply : Question input → Reply input
  | .inl index => .inl (Model.originalReply input.retained index)
  | .inr ⟨selected, .fresh question⟩ =>
      .inr ⟨selected, .fresh (StageComparison.originalReply (selectedRequest input selected) input.right question)⟩
  | .inr ⟨selected, .refine question⟩ =>
      .inr ⟨selected, .refine (Continuation.originalReplyAll
        (selectedPreparation selected.val.selection input.accuracy) question)⟩
  | .inr ⟨selected, .common question⟩ =>
      .inr ⟨selected, .common (Comparison.Observation.originalReply
        (selectedRequest input selected).source input.right.source question)⟩

/-- Forward one model request and retain its actual Full exchange before decoding. -/
private def modelRecordedForward {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input))) (index : Nat) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Option (Model.Receipt input.retained)) :=
  CheckedRecording.map (fun reply => match reply with
    | .inl receipt => some receipt
    | .inr _ => none) (CheckedRecording.query forward (.inl index))

/-- Run finite model observation with its actual evolving bank and ordered receipt occurrences.

The selected request is performed first. Subsequent requests come from the
finite replay machine, and each receives the bank returned by the preceding
acquisition. The result retains both receipt occurrences and forwarded Full
exchanges for use by the combined runner. -/
def modelObservationRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input))) :=
  Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Basic.computationUsing
    (control input.retained.program) input.request input.count
    (Receipt.Cache.readRecordedUsing (Model.modelSource input.retained) (modelRecordedForward input forward))
    (Receipt.Cache.ReadState.start (Model.modelSource input.retained) input.receiptBank)

/-- Certify the original model execution from the actual finite observation result.

The successful execution projects the returned receipt occurrences in order;
the returned state is the same state that owns the actual bank and forwarded
exchanges. A failed read preserves its original typed failure and state. -/
def modelObservationCertifiedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input))) :
    Protocol OuterQuestion OuterReply
      (Except (Receipt.Cache.ReadFailure (Model.modelSource input.retained) input.receiptBank
        (Question input) (Reply input) Error)
        (CertifiedModelRead input)) :=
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
        exact .ok ⟨⟨⟨value, final.occurrences.map (fun entry => ⟨entry.query, entry.reply.model⟩)⟩,
          Basic.Execution.ext correspondence.1 traceEq⟩, final, rfl⟩)
    (Receipt.Cache.computationUsingCertified (Model.modelSource input.retained) (modelRecordedForward input forward)
      input.request input.count (Receipt.Cache.ReadState.start (Model.modelSource input.retained) input.receiptBank))

/-- Original replies complete the finite certified model read at the original observation. -/
theorem modelObservationCertifiedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question)) :
    ∃ completed, ((modelObservationCertifiedWith input forward).run oracle).value = .ok completed ∧
      completed.execution.val.value =
        .ok (Record.record input.retained.program input.request input.count).observation := by
  have answer (index : Nat) : ∃ trace,
      ((modelRecordedForward input forward index).run oracle).value =
        .ok ⟨some (Model.originalReply input.retained index), trace⟩ := by
    refine ⟨[⟨.inl index, originalReply input (.inl index)⟩], ?_⟩
    rw [modelRecordedForward, CheckedRecording.map_run_value, CheckedRecording.query_run_value,
      answers (.inl index)]
    rfl
  obtain ⟨final, returned⟩ := Model.computationUsing_run_original input.retained
    (modelRecordedForward input forward) input.request input.count
    (Receipt.Cache.ReadState.start (Model.modelSource input.retained) input.receiptBank) oracle answer
  have projection := (Receipt.Cache.computationUsingCertified_run_value (Model.modelSource input.retained)
    (modelRecordedForward input forward) input.request input.count
    (Receipt.Cache.ReadState.start (Model.modelSource input.retained) input.receiptBank) oracle).trans returned
  unfold modelObservationCertifiedWith
  rw [Protocol.map_run_value]
  generalize actual : ((Receipt.Cache.computationUsingCertified (Model.modelSource input.retained)
    (modelRecordedForward input forward) input.request input.count
      (Receipt.Cache.ReadState.start (Model.modelSource input.retained) input.receiptBank)).run oracle).value = result
    at projection ⊢
  obtain ⟨outcome, valid⟩ := result
  dsimp only at projection
  cases projection
  exact ⟨_, rfl, rfl⟩

/-- A successful finite observation run retains the actual first selected-stage receipt. -/
theorem modelObservationRecordedWith_run_selected {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply) (observation : Replay.Observation)
    (final : ModelReadState input)
    (success : ((modelObservationRecordedWith input forward).run oracle).value = .ok (.ok observation, final)) :
    observation.selected = reading (control input.retained.program) input.selectedIndex
      (input.retained.program.stage input.selectedIndex) ∧
      ∃ first : ModelReadState input,
        ∃ receipt : Model.Receipt input.retained, receipt.index = input.selectedIndex ∧
          receipt.model = input.retained.program.stage input.selectedIndex ∧ receipt ∈ first.bank ∧
            first.occurrences = [⟨input.selectedIndex, receipt⟩] ∧ first.Extends final ∧
              receipt ∈ final.bank ∧ ∃ later, final.occurrences = [⟨input.selectedIndex, receipt⟩] ++ later := by
  have selected := Receipt.Cache.computationUsing_run_selected (Model.modelSource input.retained)
    (modelRecordedForward input forward) input.request input.count
      (Receipt.Cache.ReadState.start (Model.modelSource input.retained) input.receiptBank)
      oracle observation final success
  obtain ⟨selectedEq, first, receipt, indexEq, modelEq, member, occurrences, extension⟩ := selected
  refine ⟨selectedEq, first, receipt, indexEq, modelEq, member, ?_, extension, extension.bank_mem member, ?_⟩
  · simpa only [Input.selectedIndex, Receipt.Cache.ReadState.start, List.nil_append] using occurrences
  · obtain ⟨later, laterEq⟩ := extension.occurrences
    refine ⟨later, ?_⟩
    rw [laterEq, occurrences]
    rfl

/-- A successful finite observation replay retains the actual first selected-stage receipt. -/
theorem modelObservationRecordedWith_replay_selected {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (trace rest : Basic.Trace OuterQuestion OuterReply) (observation : Replay.Observation)
    (final : ModelReadState input)
    (success : (modelObservationRecordedWith input forward).replay trace = .ok (.ok (.ok observation, final), rest)) :
    observation.selected = reading (control input.retained.program) input.selectedIndex
      (input.retained.program.stage input.selectedIndex) ∧
      ∃ first : ModelReadState input,
        ∃ receipt : Model.Receipt input.retained, receipt.index = input.selectedIndex ∧
          receipt.model = input.retained.program.stage input.selectedIndex ∧ receipt ∈ first.bank ∧
            first.occurrences = [⟨input.selectedIndex, receipt⟩] ∧ first.Extends final ∧
              receipt ∈ final.bank ∧ ∃ later, final.occurrences = [⟨input.selectedIndex, receipt⟩] ++ later := by
  have selected := Receipt.Cache.computationUsing_replay_selected (Model.modelSource input.retained)
    (modelRecordedForward input forward)
    input.request input.count (Receipt.Cache.ReadState.start (Model.modelSource input.retained) input.receiptBank)
    trace rest observation final success
  obtain ⟨selectedEq, first, receipt, indexEq, modelEq, member, occurrences, extension⟩ := selected
  refine ⟨selectedEq, first, receipt, indexEq, modelEq, member, ?_, extension, extension.bank_mem member, ?_⟩
  · simpa only [Input.selectedIndex, Receipt.Cache.ReadState.start, List.nil_append] using occurrences
  · obtain ⟨later, laterEq⟩ := extension.occurrences
    refine ⟨later, ?_⟩
    rw [laterEq, occurrences]
    rfl

/-- Decode a fresh-stage source reply at its actual selected owner. -/
private def sourceAnswer (completed : CachedExecution input) (recorded : Recorded input) (selected : Selected input)
    (question : StageComparison.Question (selectedRequest input selected) input.right) (reply : Reply input) :
    Except (Failure input) (StageComparison.Reply (selectedRequest input selected) input.right) :=
  match reply with
    | .inr ⟨reported, .fresh response⟩ => by
        have same : reported = selected := Subtype.ext (reported.property.trans selected.property.symm)
        cases same
        exact .ok response
    | _ => .error (.sourceOperation completed recorded ⟨selected, .fresh question⟩)

/-- The saved receipt itself is a selected owner whenever its original index matches the returned receipt. -/
@[expose] def savedSelected (saved : Runner.Saved input.retained input.right) (selected : Selected input)
    (same : saved.receipt = selected.val) : Selected input := ⟨saved.receipt, same.trans selected.property⟩

/-- Record and decode one continuation request at its retained saved source owner. -/
private def refineRecordedForward {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (completed : CachedExecution input) (recorded : Recorded input)
    (saved : Runner.Saved input.retained input.right) (selected : Selected input) (same : saved.receipt = selected.val)
    (question : Continuation.Query (selectedPreparation saved.receipt.selection input.accuracy)) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Basic.Execution
        (Continuation.Query (selectedPreparation saved.receipt.selection input.accuracy))
        (SourcePoint (Horner.Real.finiteSource saved.receipt.selection.depth))
        (SourcePoint (Horner.Real.finiteSource saved.receipt.selection.depth)))) :=
  let owner := savedSelected input saved selected same
  CheckedRecording.map (fun reply => match reply with
    | .inr ⟨reported, .refine response⟩ => by
        have equal : reported = owner := Subtype.ext (reported.property.trans owner.property.symm)
        cases equal
        exact .ok ⟨response, [⟨question, response⟩]⟩
    | _ => .error (.sourceOperation completed recorded ⟨owner, .refine question⟩))
    (CheckedRecording.query forward (.inr ⟨owner, .refine question⟩))

/-- Execute the saved source continuation using finite recorded occurrences. -/
def refineRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (completed : CachedExecution input) (recorded : Recorded input)
    (saved : Runner.Saved input.retained input.right) (selected : Selected input)
    (same : saved.receipt = selected.val) :=
  Continuation.certifiedRecordedUsing (Horner.Real.finiteModulus saved.receipt.selection.depth)
    saved.left saved.leftBank input.accuracy
    (refineRecordedForward input forward completed recorded saved selected same)

/-- Original replies return the saved continuation and its actual recorded traces. -/
theorem refineRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (completed : CachedExecution input) (recorded : Recorded input)
    (saved : Runner.Saved input.retained input.right) (selected : Selected input)
    (same : saved.receipt = selected.val) :
    ∃ innerTrace stageTrace,
      ((refineRecordedWith input forward completed recorded saved selected same).run oracle).value =
      .ok ⟨.ok ⟨.ok ⟨(producer (Horner.Real.finiteModulus saved.receipt.selection.depth)).advanceCached
        saved.leftBank saved.left input.accuracy, rfl⟩, stageTrace⟩, innerTrace⟩ := by
  apply Continuation.certifiedRecordedUsing_original
  intro question
  let owner := savedSelected input saved selected same
  let fullQuestion : Question input := .inr ⟨owner, .refine question⟩
  refine ⟨[⟨fullQuestion, originalReply input fullQuestion⟩],
    [⟨question, Continuation.originalReplyAll (selectedPreparation saved.receipt.selection input.accuracy)
      question⟩], ?_⟩
  unfold refineRecordedForward
  rw [CheckedRecording.map_run_value, CheckedRecording.query_run_value, answers fullQuestion]
  rfl

/-- Decode a common-point reply at its original selected source owner. -/
private def commonAnswer (completed : CachedExecution input) (recorded : Recorded input)
    (owner : Selected input) (question : Comparison.Observation.Query) (reply : Reply input) :
    Except (Failure input) (Comparison.Observation.Reply (selectedRequest input owner).source input.right.source) :=
  match reply with
  | .inr ⟨reported, .common response⟩ => by
      have equal : reported = owner := Subtype.ext (reported.property.trans owner.property.symm)
      cases equal
      exact .ok response
  | _ => .error (.sourceOperation completed recorded ⟨owner, .common question⟩)

/-- Forward one common miss while retaining transport and original source failures separately. -/
private def commonForwardWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (completed : CachedExecution input) (recorded : Recorded input) (owner : Selected input)
    (question : Comparison.Observation.Query) : Protocol OuterQuestion OuterReply
      (Except (Sum Error (Failure input))
        (Comparison.Observation.Reply (selectedRequest input owner).source input.right.source)) :=
  (forward (.inr ⟨owner, .common question⟩)).map fun returned => match returned with
    | .error failure => .error (.inl failure)
    | .ok reply => match commonAnswer input completed recorded owner question reply with
      | .error failure => .error (.inr failure)
      | .ok response => .ok response

/-- Forward a common miss and retain its exact original Full question and reply. -/
private def commonRecordedForward {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (completed : CachedExecution input) (recorded : Recorded input) (owner : Selected input)
    (question : Comparison.Observation.Query) :=
  CheckedRecording.map (commonAnswer input completed recorded owner question)
    (CheckedRecording.query forward (.inr ⟨owner, .common question⟩))

/-- Compare a continued frontier while recording its actual Full questions and replies.

The original source failure is retained with those exchanges. A transport
failure remains separate and the outer protocol retains its own trace. -/
def commonRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (completed : CachedExecution input) (recorded : Recorded input)
    (saved : Runner.Saved input.retained input.right) (selected : Selected input) (same : saved.receipt = selected.val)
    (step : Producer.Continuation (producer (Horner.Real.finiteModulus saved.receipt.selection.depth)) saved.left) :=
  Cache.executionRecordedWith (saved.continuationBank step) saved.rightBank
    (commonRecordedForward input forward completed recorded (savedSelected input saved selected same))
    step.frontier saved.rightFrontier

/-- Compare the continued frontier through its retained banks and a finite checked forwarder.

Successful comparisons retain the complete cache-miss execution. A failed
forward or original source operation stops the finite protocol at that request;
the protocol itself retains its outer trace. -/
def commonWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (completed : CachedExecution input) (recorded : Recorded input)
    (saved : Runner.Saved input.retained input.right) (selected : Selected input) (same : saved.receipt = selected.val)
    (step : Producer.Continuation (producer (Horner.Real.finiteModulus saved.receipt.selection.depth)) saved.left) :=
  Cache.executionWith (saved.continuationBank step) saved.rightBank
    (commonForwardWith input forward completed recorded (savedSelected input saved selected same))
    step.frontier saved.rightFrontier

/-- Original forwarded replies preserve the complete finite common execution.

The returned execution includes the original ordered cache-miss questions and
replies. The forwarder's separate outer trace is retained by its protocol. -/
theorem commonWith_original_execution {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (completed : CachedExecution input) (recorded : Recorded input)
    (saved : Runner.Saved input.retained input.right) (selected : Selected input) (same : saved.receipt = selected.val)
    (step : Producer.Continuation (producer (Horner.Real.finiteModulus saved.receipt.selection.depth)) saved.left) :
    ((commonWith input forward completed recorded saved selected same step).run oracle).value =
      ((Cache.executionWith (saved.continuationBank step) saved.rightBank
        (fun question => (Protocol.query question).map fun reply =>
          (Except.ok reply : Except (Sum Error (Failure input)) _))
        step.frontier saved.rightFrontier).run
          (Comparison.Observation.originalReply (Horner.Real.finiteSource saved.receipt.selection.depth)
            input.right.source)).value := by
  unfold commonWith
  apply Cache.executionWith_value_congr
  intro question
  rw [commonForwardWith, Protocol.map_run_value, answers, Protocol.map_run_value]
  rfl

/-- Original replies complete the recorded common comparison at the supplied owners and banks.

The returned executions retain their actual traces. The comparison value is
the certified common refinement of the supplied frontiers. -/
private theorem commonRecordedExecution_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (completed : CachedExecution input) (recorded : Recorded input) (owner : Selected input)
    (leftBank : List (SourcePoint (selectedRequest input owner).source))
    (rightBank : List (SourcePoint input.right.source))
    (left : SourceFrontier (selectedRequest input owner).source) (right : SourceFrontier input.right.source)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question)) :
    ∃ execution, ((Cache.executionRecordedWith leftBank rightBank
      (commonRecordedForward input forward completed recorded owner) left right).run oracle).value = .ok execution ∧
      ∃ common, execution.value = .ok common ∧ common.value = .ok ⟨commonReadings left right, rfl⟩ := by
  let traces : Comparison.Observation.Query → Basic.Trace (Question input) (Reply input) := fun question =>
    let fullQuestion : Question input := .inr ⟨owner, .common question⟩
    [⟨fullQuestion, originalReply input fullQuestion⟩]
  have forwarded (question : Comparison.Observation.Query) :
      ((commonRecordedForward input forward completed recorded owner question).run oracle).value =
        .ok ⟨.ok (Comparison.Observation.originalReply (selectedRequest input owner).source
          input.right.source question), traces question⟩ := by
    let fullQuestion : Question input := .inr ⟨owner, .common question⟩
    rw [commonRecordedForward, CheckedRecording.map_run_value, CheckedRecording.query_run_value,
      answers fullQuestion]
    rfl
  obtain ⟨outer, inner, returned, compared, valid⟩ := Cache.executionRecordedWith_original leftBank rightBank
    (commonRecordedForward input forward completed recorded owner) left right oracle traces forwarded
  exact ⟨outer, returned, inner, compared, valid⟩

/-- Build the chosen runner data from the exact returned receipt execution. -/
@[expose] def Chosen.ofExecution (completed : CachedExecution input) (observation : Replay.Observation)
    (success : completed.execution.val.value = .ok observation) : Chosen input :=
  let recorded := Receipt.Cache.recorded (Model.modelSource input.retained) input.request input.count
    completed.execution observation success
  let selected := completed.selected input observation success
  ⟨completed, recorded, success, selected, rfl,
    completed.firstReceipt_model input observation success⟩

/-- Record the actual Full exchange for one selected left-stage source occurrence. -/
private def changedLeftRecordedForward {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (entry : Continuous.Observation.Entry (selectedRequest input chosen.selected).preparation) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Basic.Execution
        (StageComparison.Question (selectedRequest input chosen.selected) input.right)
        (StageComparison.Reply (selectedRequest input chosen.selected) input.right)
        (Except (StageComparison.Failure (selectedRequest input chosen.selected) input.right)
          (SourcePoint (selectedRequest input chosen.selected).source)))) :=
  let question : StageComparison.Question (selectedRequest input chosen.selected) input.right := .left entry
  CheckedRecording.map (fun reply => match sourceAnswer input chosen.completed chosen.recorded chosen.selected
      question reply with
    | .error failure => .error failure
    | .ok response => .ok ⟨match response with
      | .left point => .ok point
      | .right _ | .common _ => .error (.operation question), [⟨question, response⟩]⟩)
    (CheckedRecording.query forward (.inr ⟨chosen.selected, .fresh question⟩))

/-- Construct the changed left stage from its actual finite recorded source occurrences. -/
def changedLeftRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Basic.Execution
        (StageComparison.Question (selectedRequest input chosen.selected) input.right)
        (StageComparison.Reply (selectedRequest input chosen.selected) input.right)
        (Except (StageComparison.Failure (selectedRequest input chosen.selected) input.right)
          (Source.Result policy schedule extraDepth chosen.selected.val.index input.accuracy)))) :=
  let request := selectedRequest input chosen.selected
  let prepared := request.preparation
  CheckedRecording.map (fun returned => returned.map fun execution =>
    ⟨execution.value.map fun cells =>
      assembleSelected request.retained request.index request.selection request.selection_eq request.stage
        request.stage_eq request.accuracy
        ⟨resultFromCells prepared [] cells,
          resultFromCells_eq_build (Horner.Real.finiteModulus request.selection.depth) [] request.accuracy cells⟩,
      execution.trace⟩)
    (certifiedCellsRecordedUsing prepared [] StageComparison.Failure.left
      (changedLeftRecordedForward input forward chosen) prepared.partition.intervals.attach)

/-- Original replies construct the selected left stage with its actual recorded exchanges. -/
theorem changedLeftRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (chosen : Chosen input) :
    ∃ innerTrace stageTrace, ((changedLeftRecordedWith input forward chosen).run oracle).value =
      .ok ⟨.ok ⟨.ok (Source.build policy schedule extraDepth chosen.selected.val.index input.accuracy),
        stageTrace⟩, innerTrace⟩ := by
  let request := selectedRequest input chosen.selected
  have forwarded : ∀ entry : Continuous.Observation.Entry request.preparation,
      SourcePoint.findCached ([] : List (SourcePoint request.source)) entry.val.start = none →
        ∃ innerTrace stageTrace,
        ((changedLeftRecordedForward input forward chosen entry).run oracle).value =
          .ok ⟨.ok ⟨.ok (Continuous.Observation.originalReply request.preparation entry), stageTrace⟩,
            innerTrace⟩ := by
    intro entry _
    let question : StageComparison.Question request input.right := .left entry
    let fullQuestion : Question input := .inr ⟨chosen.selected, .fresh question⟩
    refine ⟨[⟨fullQuestion, originalReply input fullQuestion⟩],
      [⟨question, StageComparison.originalReply request input.right question⟩], ?_⟩
    rw [changedLeftRecordedForward, CheckedRecording.map_run_value, CheckedRecording.query_run_value,
      answers fullQuestion]
    rfl
  obtain ⟨innerTrace, stageTrace, returned⟩ := certifiedCellsRecordedUsing_original
    request.preparation [] StageComparison.Failure.left (changedLeftRecordedForward input forward chosen)
    oracle forwarded request.preparation.partition.intervals.attach
  refine ⟨innerTrace, stageTrace, ?_⟩
  rw [changedLeftRecordedWith, CheckedRecording.map_run_value, returned]
  dsimp only [Except.map]
  congr 4
  apply congrArg Except.ok
  unfold assembleSelected
  exact assembleAt_eq_build policy schedule extraDepth request.index request.retained.program
    request.retained.program_eq request.stage request.stage_eq request.accuracy _

/-- Record an actual fresh right-stage source exchange at its selected Full owner. -/
private def freshRightRecordedForward {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (entry : Continuous.Observation.Entry input.right.preparation) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Basic.Execution
        (StageComparison.Question (selectedRequest input chosen.selected) input.right)
        (StageComparison.Reply (selectedRequest input chosen.selected) input.right)
        (Except (StageComparison.Failure (selectedRequest input chosen.selected) input.right)
          (SourcePoint input.right.source)))) :=
  let question : StageComparison.Question (selectedRequest input chosen.selected) input.right := .right entry
  CheckedRecording.map (fun reply => match sourceAnswer input chosen.completed chosen.recorded chosen.selected
      question reply with
    | .error failure => .error failure
    | .ok response => .ok ⟨match response with
      | .right point => .ok point
      | .left _ | .common _ => .error (.operation question), [⟨question, response⟩]⟩)
    (CheckedRecording.query forward (.inr ⟨chosen.selected, .fresh question⟩))

/-- Construct the original right stage from its finite recorded source occurrences. -/
def freshRightRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Basic.Execution
        (StageComparison.Question (selectedRequest input chosen.selected) input.right)
        (StageComparison.Reply (selectedRequest input chosen.selected) input.right)
        (Except (StageComparison.Failure (selectedRequest input chosen.selected) input.right)
          (Source.Result rightPolicy rightSchedule rightExtra input.right.index input.right.accuracy)))) :=
  let request := input.right
  let prepared := request.preparation
  CheckedRecording.map (fun returned => returned.map fun execution =>
    ⟨execution.value.map fun cells =>
      assembleSelected request.retained request.index request.selection request.selection_eq request.stage
        request.stage_eq request.accuracy
        ⟨resultFromCells prepared [] cells,
          resultFromCells_eq_build (Horner.Real.finiteModulus request.selection.depth) [] request.accuracy cells⟩,
      execution.trace⟩)
    (certifiedCellsRecordedUsing prepared [] StageComparison.Failure.right
      (freshRightRecordedForward input forward chosen) prepared.partition.intervals.attach)

/-- Original replies construct the original right stage with its recorded exchanges. -/
theorem freshRightRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (chosen : Chosen input) :
    ∃ innerTrace stageTrace, ((freshRightRecordedWith input forward chosen).run oracle).value =
      .ok ⟨.ok ⟨.ok (Source.build rightPolicy rightSchedule rightExtra input.right.index input.right.accuracy),
        stageTrace⟩, innerTrace⟩ := by
  let request := input.right
  have forwarded : ∀ entry : Continuous.Observation.Entry request.preparation,
      SourcePoint.findCached ([] : List (SourcePoint request.source)) entry.val.start = none →
        ∃ innerTrace stageTrace,
        ((freshRightRecordedForward input forward chosen entry).run oracle).value =
          .ok ⟨.ok ⟨.ok (Continuous.Observation.originalReply request.preparation entry), stageTrace⟩,
            innerTrace⟩ := by
    intro entry _
    let question : StageComparison.Question (selectedRequest input chosen.selected) request := .right entry
    let fullQuestion : Question input := .inr ⟨chosen.selected, .fresh question⟩
    refine ⟨[⟨fullQuestion, originalReply input fullQuestion⟩],
      [⟨question, StageComparison.originalReply (selectedRequest input chosen.selected) request question⟩], ?_⟩
    rw [freshRightRecordedForward, CheckedRecording.map_run_value, CheckedRecording.query_run_value,
      answers fullQuestion]
    rfl
  obtain ⟨innerTrace, stageTrace, returned⟩ := certifiedCellsRecordedUsing_original
    request.preparation [] StageComparison.Failure.right (freshRightRecordedForward input forward chosen)
    oracle forwarded request.preparation.partition.intervals.attach
  refine ⟨innerTrace, stageTrace, ?_⟩
  rw [freshRightRecordedWith, CheckedRecording.map_run_value, returned]
  dsimp only [Except.map]
  congr 4
  apply congrArg Except.ok
  unfold assembleSelected
  exact assembleAt_eq_build rightPolicy rightSchedule rightExtra request.index request.retained.program
    request.retained.program_eq request.stage request.stage_eq request.accuracy _

/-- Forward one fresh common request, retaining its Full exchange and failure layer. -/
private def freshCommonRecordedForward {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (question : Comparison.Observation.Query) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Sum (Failure input) (StageComparison.Failure (selectedRequest input chosen.selected) input.right))
        (Comparison.Observation.Reply (selectedRequest input chosen.selected).source input.right.source)) :=
  let stageQuestion : StageComparison.Question (selectedRequest input chosen.selected) input.right := .common question
  CheckedRecording.map (fun reply => match sourceAnswer input chosen.completed chosen.recorded chosen.selected
      stageQuestion reply with
    | .error failure => .error (.inl failure)
    | .ok response => match response with
      | .common common => .ok common
      | .left _ | .right _ => .error (.inr (.operation stageQuestion)))
    (CheckedRecording.query forward (.inr ⟨chosen.selected, .fresh stageQuestion⟩))

/-- Construct both fresh stages and their common comparison from finite recorded requests. -/
def freshRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Result input)) :=
  CheckedRecording.bind (changedLeftRecordedWith input forward chosen) fun first => match first with
  | .error failure => CheckedRecording.pure (.error failure)
  | .ok leftExecution => match leftExecution.value with
    | .error invalid =>
        CheckedRecording.pure (.error (.source chosen.completed chosen.recorded chosen.selected invalid))
    | .ok leftStage =>
      CheckedRecording.bind (freshRightRecordedWith input forward chosen) fun second => match second with
      | .error failure => CheckedRecording.pure (.error failure)
      | .ok rightExecution => match rightExecution.value with
        | .error invalid =>
            CheckedRecording.pure (.error (.source chosen.completed chosen.recorded chosen.selected invalid))
        | .ok rightStage =>
          let left := StageComparison.retainedFrontier (selectedRequest input chosen.selected) leftStage
          let right := StageComparison.retainedFrontier input.right rightStage
          CheckedRecording.map (fun returned => match returned with
            | .error (.inl failure) => .error failure
            | .error (.inr failure) => .error (.source chosen.completed chosen.recorded chosen.selected failure)
            | .ok execution => match execution.value with
              | .error invalid => .error (.source chosen.completed chosen.recorded chosen.selected (.common invalid))
              | .ok common =>
                  let comparison : StageComparison.Compared (selectedRequest input chosen.selected) input.right :=
                    ⟨leftStage, rightStage, common⟩
                  let saved := Runner.Saved.ofCompared input.retained chosen.selected.val input.accuracy input.right
                    comparison
                  .ok ⟨chosen, saved, .fresh comparison, rfl,
                    Runner.Saved.ofCompared_accurate input.retained chosen.selected.val input.accuracy input.right
                      comparison⟩)
            (Cache.executionRecordedWith [] [] (freshCommonRecordedForward input forward chosen) left right)

/-- Compare the selected new left stage with the original saved right frontier through a finite forwarder. -/
def changedCommonWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (stage : Source.Result policy schedule extraDepth chosen.selected.val.index input.accuracy) :=
  let left := StageComparison.retainedFrontier (selectedRequest input chosen.selected) stage
  Cache.executionWith (left.cells.map fun cell => cell.item) saved.rightBank
    (commonForwardWith input forward chosen.completed chosen.recorded chosen.selected) left saved.rightFrontier

/-- Compare a new left stage while recording its actual Full questions and replies. -/
def changedCommonRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (stage : Source.Result policy schedule extraDepth chosen.selected.val.index input.accuracy) :=
  let left := StageComparison.retainedFrontier (selectedRequest input chosen.selected) stage
  Cache.executionRecordedWith (left.cells.map fun cell => cell.item) saved.rightBank
    (commonRecordedForward input forward chosen.completed chosen.recorded chosen.selected) left saved.rightFrontier

/-- Original forwarded replies preserve the complete finite changed-stage common execution. -/
theorem changedCommonWith_original_execution {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (stage : Source.Result policy schedule extraDepth chosen.selected.val.index input.accuracy) :
    let left := StageComparison.retainedFrontier (selectedRequest input chosen.selected) stage
    ((changedCommonWith input forward chosen saved stage).run oracle).value =
      ((Cache.executionWith (left.cells.map fun cell => cell.item) saved.rightBank
        (fun question => (Protocol.query question).map fun reply =>
          (Except.ok reply : Except (Sum Error (Failure input)) _)) left saved.rightFrontier).run
            (Comparison.Observation.originalReply (selectedRequest input chosen.selected).source
              input.right.source)).value := by
  unfold changedCommonWith
  apply Cache.executionWith_value_congr
  intro question
  rw [commonForwardWith, Protocol.map_run_value, answers, Protocol.map_run_value]
  rfl

/-- Finish the changed-stage comparison using its actual returned common execution. -/
@[expose] def changedFinish (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (present : saved ∈ input.saved) (different : saved.receipt.index ≠ chosen.selected.val.index)
    (stage : Source.Result policy schedule extraDepth chosen.selected.val.index input.accuracy)
    (second : Except (Failure input)
      (Basic.Execution Comparison.Observation.Query
        (Comparison.Observation.Reply (selectedRequest input chosen.selected).source input.right.source)
        (Except Comparison.Observation.Failure
          (Comparison.Observation.Certified
            (StageComparison.retainedFrontier (selectedRequest input chosen.selected) stage) saved.rightFrontier)))) :
    Except (Failure input) (Result input) :=
  match second with
  | .error failure => .error failure
  | .ok execution => match execution.value with
    | .error invalid => .error (.changedCommon chosen.completed chosen.recorded saved chosen.selected stage invalid)
    | .ok common =>
        .ok ⟨chosen, saved.afterStage chosen.selected.val input.accuracy stage common,
          .changed saved present different stage common, rfl,
          saved.afterStage_accurate chosen.selected.val input.accuracy stage common⟩

/-- Build the changed stage through a checked forwarder and retain its actual Full execution. -/
def changedRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (present : saved ∈ input.saved) (different : saved.receipt.index ≠ chosen.selected.val.index) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Result input)) :=
  CheckedRecording.bind (changedLeftRecordedWith input forward chosen) fun first => match first with
    | .error failure => CheckedRecording.pure (.error failure)
    | .ok execution => match execution.value with
      | .error invalid =>
          CheckedRecording.pure (.error (.source chosen.completed chosen.recorded chosen.selected invalid))
      | .ok stage => CheckedRecording.map (changedFinish input chosen saved present different stage)
          (changedCommonRecordedWith input forward chosen saved stage)

/-- Finish a saved-frontier continuation using its actual returned common execution. -/
@[expose] def savedFinish (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (present : saved ∈ input.saved) (same : saved.receipt = chosen.selected.val) (certified : SavedStep input saved)
    (second : Except (Failure input)
      (Basic.Execution Comparison.Observation.Query
        (Comparison.Observation.Reply (selectedRequest input (savedSelected input saved chosen.selected same)).source
          input.right.source)
        (Except Comparison.Observation.Failure
          (Comparison.Observation.Certified certified.val.frontier saved.rightFrontier)))) :
    Except (Failure input) (Result input) :=
  match second with
  | .error failure => .error failure
  | .ok execution => match execution.value with
    | .error invalid => .error (.common chosen.completed chosen.recorded saved certified.val invalid)
    | .ok common => by
        have sameRequest : certified.val.request = input.accuracy :=
          (congrArg (fun step => step.request) certified.property).trans
            (Producer.advanceCached_request _ _ _ _)
        let width := (integralBound certified.val.frontier.cells).width
        have toleranceEq : certified.val.request.tolerance = input.accuracy.tolerance :=
          congrArg AccuracyRequest.tolerance sameRequest
        have accurate : width < input.accuracy.tolerance :=
          Eq.mp (congrArg (fun tolerance : Fraction.Rational => width < tolerance) toleranceEq)
            certified.val.accurate
        exact .ok ⟨chosen, saved.afterContinuation certified.val common,
          .refined saved present same certified common, same, accurate⟩

/-- Reuse or refine a saved comparison while retaining its actual Full execution. -/
def savedRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (present : saved ∈ input.saved) (same : saved.receipt = chosen.selected.val) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Result input)) := by
  if adequate : (integralBound saved.left.cells).width < input.accuracy.tolerance then
    exact CheckedRecording.pure (.ok ⟨chosen, saved, .reused saved present same adequate, same, adequate⟩)
  else
    exact CheckedRecording.bind
      (refineRecordedWith input forward chosen.completed chosen.recorded saved chosen.selected same)
      fun first => match first with
      | .error failure => CheckedRecording.pure (.error failure)
      | .ok execution => match execution.value with
        | .error invalid => CheckedRecording.pure (.error (.refine chosen.completed chosen.recorded saved invalid))
        | .ok certified => CheckedRecording.map (savedFinish input chosen saved present same certified)
            (commonRecordedWith input forward chosen.completed chosen.recorded saved chosen.selected same certified.val)

/-- An adequate saved comparison is returned unchanged without inner or outer requests. -/
theorem savedRecordedWith_reused {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (present : saved ∈ input.saved) (same : saved.receipt = chosen.selected.val)
    (adequate : (integralBound saved.left.cells).width < input.accuracy.tolerance)
    (oracle : OuterQuestion → OuterReply) :
    ((savedRecordedWith input forward chosen saved present same).run oracle).value =
      .ok ⟨.ok ⟨chosen, saved, .reused saved present same adequate, same, adequate⟩, []⟩ ∧
      ((savedRecordedWith input forward chosen saved present same).run oracle).trace = [] := by
  unfold savedRecordedWith
  rw [dite_eq_left adequate]
  exact ⟨rfl, rfl⟩

/-- Select the original fresh, saved or changed branch using the retained comparisons. -/
@[expose] def comparisonUsing {Output : Type} (chosen : Chosen input) (fresh : Unit → Output)
    (saved : (saved : Runner.Saved input.retained input.right) → saved ∈ input.saved →
      saved.receipt = chosen.selected.val → Output)
    (changed : (saved : Runner.Saved input.retained input.right) → saved ∈ input.saved →
      saved.receipt.index ≠ chosen.selected.val.index → Output) : Output :=
  match Runner.Saved.findAdequate chosen.selected.val.index input.accuracy input.saved with
  | some found =>
      saved found.val found.property.1
        (Model.Receipt.eq_of_index found.val.receipt chosen.selected.val found.property.2.1)
  | none =>
      match Runner.Saved.findStage chosen.selected.val.index input.saved with
      | some found =>
          saved found.val found.property.1
            (Model.Receipt.eq_of_index found.val.receipt chosen.selected.val found.property.2)
      | none =>
          match present : input.saved with
          | [] => fresh ()
          | retained :: remaining =>
              let member : retained ∈ input.saved := present.symm ▸ List.Mem.head remaining
              if same : retained.receipt.index = chosen.selected.val.index then
                saved retained member (Model.Receipt.eq_of_index retained.receipt chosen.selected.val same)
              else changed retained member same

/-- Select and execute the actual source-comparison branch through a checked forwarder. -/
def comparisonRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (chosen : Chosen input) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Result input)) :=
  comparisonUsing input chosen (fun _ => freshRecordedWith input forward chosen)
    (savedRecordedWith input forward chosen) (changedRecordedWith input forward chosen)

/-- Run the original model and source comparison with checked forwarding and its complete Full execution. -/
def executionRecordedWith {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input))) :
    CheckedRecording OuterQuestion OuterReply (Question input) (Reply input) Error
      (Except (Failure input) (Result input)) :=
  Protocol.bind (modelObservationCertifiedWith input forward) fun modelResult =>
    match modelResult with
    | .error (.transport error _) => Protocol.pure (.error error)
    | .error (.invalid invalid state _) => Protocol.pure (.ok ⟨.error (.model invalid), state.exchanges⟩)
    | .ok completed =>
        match success : completed.execution.val.value with
        | .error failure => Protocol.pure (.ok ⟨.error (.runner completed failure success),
            completed.state.exchanges⟩)
        | .ok observation =>
            Protocol.map (fun result => result.map fun execution =>
              ⟨execution.value, completed.state.exchanges ++ execution.trace⟩)
              (comparisonRecordedWith input forward (Chosen.ofExecution input completed observation success))

/-- Run the original model requests, then reuse or continue the actual saved source comparison. -/
def computation : Protocol (Question input) (Reply input) (Except (Failure input) (Result input)) :=
  Protocol.map (fun result => match result with
    | .error impossible => nomatch impossible
    | .ok execution => execution.value)
    (executionRecordedWith input (fun question =>
      Protocol.map (fun reply => (Except.ok reply : Except Empty (Reply input))) (Protocol.query question)))

/-- Continue from the actual returned model bank and source comparison on the same original owners. -/
@[expose] def Result.continuation (result : Result input) (request : CertifiedProgram.Request)
    (count : Nat) (accuracy : AccuracyRequest) :
    Input policy rightPolicy schedule rightSchedule extraDepth rightExtra :=
  let saved := if SourceProgress.reuses input result.toChosen result.progress then input.saved
    else result.comparison :: input.saved
  ⟨input.retained, result.completed.bank, request, count, accuracy, input.right, saved⟩

/-- The returned comparison bounds the exact selected sample in the returned runner record. -/
theorem Result.selected_difference_le_actual (result : Result input) :
    Fraction.abs (result.recorded.observation.selected.sample.re - input.right.stage.sample.re) ≤
      (integralBound result.comparison.left.cells).width +
        (integralBound result.comparison.rightFrontier.cells).width + result.comparison.common.val.pointBudget := by
  have sample_eq : result.recorded.observation.selected.sample = result.selected.val.model.sample :=
    (Runner.selected_sample result.recorded).trans (congrArg (fun model => model.sample) result.selected_model.symm)
  have savedModel := congrArg (fun receipt => receipt.model.sample) result.comparison_receipt
  rw [sample_eq, ← savedModel]
  exact result.comparison.samples_difference_le

/-- The actual returned sample is the approximation sample of its retained source anchor.

The index belongs to the same returned model receipt as the anchor. This
identity uses the original model and program retained by the comparison.
-/
theorem Result.selected_sample_approximation (result : Result input) :
    result.recorded.observation.selected.sample =
      result.comparison.leftAnchor.program.approximation.sample result.comparison.receipt.index := by
  have sameModel : result.comparison.leftAnchor.stage = result.selected.val.model :=
    result.comparison.leftModel.trans (congrArg (fun receipt => receipt.model) result.comparison_receipt)
  have selected : result.recorded.observation.selected.sample = result.comparison.leftAnchor.stage.sample :=
    (Runner.selected_sample result.recorded).trans
      ((congrArg (fun model => model.sample) result.selected_model.symm).trans
        (congrArg (fun model => model.sample) sameModel.symm))
  rw [result.comparison.leftAnchor.stage_eq] at selected
  exact selected

/-- The actual selected runner sample is its retained finite Taylor sample minus one. -/
theorem Result.selected_sample_taylor (result : Result input) :
    result.recorded.observation.selected.sample =
      Horner.Sample.sample 1 (result.selected.val.selection.depth + 1) - 1 := by
  calc
    _ = result.selected.val.model.sample :=
      (Runner.selected_sample result.recorded).trans
        (congrArg (fun model => model.sample) result.selected_model.symm)
    _ = (result.selected.val.selection.snapshot extraDepth).sample :=
      congrArg (fun model => model.sample) (selected_model_eq_snapshot input result.selected)
    _ = _ := Selection.snapshot_sample result.selected.val.selection extraDepth

/-- The retained source anchor's output name agrees with the existing exponential-minus-one name.

This is an operational comparison of the two names at later finite requests;
it does not assign an arbitrary accuracy to this one selected sample.
-/
def Result.output_equivalent_existing (result : Result input) :
    Gaussian.Equivalence.NamedEquivalent result.comparison.leftAnchor.program.output.name
      Equivalence.Reference.exponentialMinusOne := by
  rw [result.comparison.leftAnchor.program_eq]
  exact Equivalence.Existing.output_equivalent_existing policy schedule extraDepth

/-- The original runner records with the same owner, request and count are equal. -/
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

/-- Original replies complete the recorded changed-stage branch at its actual chosen owner. -/
private theorem changedRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (present : saved ∈ input.saved) (different : saved.receipt.index ≠ chosen.selected.val.index) :
    ∃ result trace, ((changedRecordedWith input forward chosen saved present different).run oracle).value =
      .ok ⟨.ok result, trace⟩ ∧ result.toChosen = chosen := by
  obtain ⟨innerTrace, stageTrace, leftDone⟩ := changedLeftRecordedWith_original input forward oracle answers chosen
  unfold changedRecordedWith CheckedRecording.bind
  rw [Protocol.bind_run_value, leftDone]
  dsimp only
  let stage := Source.build policy schedule extraDepth chosen.selected.val.index input.accuracy
  let left := StageComparison.retainedFrontier (selectedRequest input chosen.selected) stage
  obtain ⟨execution, returned, common, compared, valid⟩ := commonRecordedExecution_original
    input forward chosen.completed chosen.recorded chosen.selected (left.cells.map fun cell => cell.item)
    saved.rightBank left saved.rightFrontier oracle answers
  dsimp only [stage, left] at returned compared valid
  unfold changedCommonRecordedWith CheckedRecording.map
  rw [Protocol.map_run_value, Protocol.map_run_value, returned]
  dsimp only
  rw [compared]
  dsimp only [changedFinish]
  rw [valid]
  exact ⟨_, _, rfl, rfl⟩

/-- Original replies return a recorded saved comparison at the actual chosen owner. -/
private theorem savedRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (chosen : Chosen input) (saved : Runner.Saved input.retained input.right)
    (present : saved ∈ input.saved) (same : saved.receipt = chosen.selected.val) :
    ∃ result trace, ((savedRecordedWith input forward chosen saved present same).run oracle).value =
      .ok ⟨.ok result, trace⟩ ∧ result.toChosen = chosen := by
  unfold savedRecordedWith
  by_cases adequate : (integralBound saved.left.cells).width < input.accuracy.tolerance
  · rw [dite_eq_left adequate]
    exact ⟨_, _, rfl, rfl⟩
  · rw [dite_eq_right adequate]
    obtain ⟨firstTrace, stageTrace, refined⟩ := refineRecordedWith_original input forward oracle answers
      chosen.completed chosen.recorded saved chosen.selected same
    rw [CheckedRecording.bind_run_success _ _ _ _ refined]
    dsimp only
    let step := (producer (Horner.Real.finiteModulus saved.receipt.selection.depth)).advanceCached
      saved.leftBank saved.left input.accuracy
    obtain ⟨execution, returned, common, compared, valid⟩ := commonRecordedExecution_original
      input forward chosen.completed chosen.recorded (savedSelected input saved chosen.selected same)
      (saved.continuationBank step) saved.rightBank step.frontier saved.rightFrontier oracle answers
    dsimp only [step] at returned compared valid
    unfold commonRecordedWith CheckedRecording.map
    rewrite (config := {transparency := .default}) [Protocol.map_run_value]
    dsimp only [savedSelected, selectedRequest, StageComparison.Request.withSelected] at returned compared valid ⊢
    rw [returned]
    dsimp only
    rw [compared]
    dsimp only [savedFinish]
    rw [valid]
    exact ⟨_, _, rfl, rfl⟩

/-- Original replies complete the finite fresh comparison at the actual chosen owner. -/
private theorem freshRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (chosen : Chosen input) :
    ∃ result trace, ((freshRecordedWith input forward chosen).run oracle).value =
      .ok ⟨.ok result, trace⟩ ∧ result.toChosen = chosen := by
  obtain ⟨leftTrace, leftStageTrace, leftDone⟩ := changedLeftRecordedWith_original input forward oracle answers chosen
  obtain ⟨rightTrace, rightStageTrace, rightDone⟩ := freshRightRecordedWith_original input forward oracle answers chosen
  let leftStage := Source.build policy schedule extraDepth chosen.selected.val.index input.accuracy
  let rightStage := Source.build rightPolicy rightSchedule rightExtra input.right.index input.right.accuracy
  let left := StageComparison.retainedFrontier (selectedRequest input chosen.selected) leftStage
  let right := StageComparison.retainedFrontier input.right rightStage
  let traces : Comparison.Observation.Query → Basic.Trace (Question input) (Reply input) := fun question =>
    let fullQuestion : Question input := .inr ⟨chosen.selected, .fresh (.common question)⟩
    [⟨fullQuestion, originalReply input fullQuestion⟩]
  have forwarded (question : Comparison.Observation.Query) :
      ((freshCommonRecordedForward input forward chosen question).run oracle).value =
        .ok ⟨.ok (Comparison.Observation.originalReply (selectedRequest input chosen.selected).source
          input.right.source question), traces question⟩ := by
    let fullQuestion : Question input := .inr ⟨chosen.selected, .fresh (.common question)⟩
    rw [freshCommonRecordedForward, CheckedRecording.map_run_value, CheckedRecording.query_run_value,
      answers fullQuestion]
    rfl
  obtain ⟨outer, common, returned, compared, valid⟩ := Cache.executionRecordedWith_original
    [] [] (freshCommonRecordedForward input forward chosen) left right oracle traces forwarded
  unfold freshRecordedWith CheckedRecording.bind
  rw [Protocol.bind_run_value, leftDone]
  dsimp only
  rw [Protocol.map_run_value, Protocol.bind_run_value, rightDone]
  dsimp only
  unfold CheckedRecording.map
  rw [Protocol.map_run_value, Protocol.map_run_value, returned]
  dsimp only
  rw [compared]
  dsimp only
  rw [valid]
  exact ⟨_, _, rfl, rfl⟩

/-- Original replies complete every recorded comparison branch at the actual chosen owner. -/
private theorem comparisonRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question))
    (chosen : Chosen input) :
    ∃ result trace, ((comparisonRecordedWith input forward chosen).run oracle).value =
      .ok ⟨.ok result, trace⟩ ∧ result.toChosen = chosen := by
  unfold comparisonRecordedWith comparisonUsing
  split
  · rename_i found foundEq
    exact savedRecordedWith_original input forward oracle answers chosen found.val found.property.1
      (Model.Receipt.eq_of_index found.val.receipt chosen.selected.val found.property.2.1)
  · split
    · rename_i found foundEq
      exact savedRecordedWith_original input forward oracle answers chosen found.val found.property.1
        (Model.Receipt.eq_of_index found.val.receipt chosen.selected.val found.property.2)
    · split
      · exact freshRecordedWith_original input forward oracle answers chosen
      · rename_i saved remaining present
        by_cases same : saved.receipt.index = chosen.selected.val.index
        · rw [dite_eq_left same]
          exact savedRecordedWith_original input forward oracle answers chosen saved
            (present.symm ▸ List.Mem.head remaining)
            (Model.Receipt.eq_of_index saved.receipt chosen.selected.val same)
        · rw [dite_eq_right same]
          exact changedRecordedWith_original input forward oracle answers chosen saved
            (present.symm ▸ List.Mem.head remaining) same

/-- Original replies complete the recorded runner and retain its original runner record.

The supplied forwarder answers each actual request with its original reply.
The returned trace is the execution's own ordered sequence of Full exchanges. -/
theorem executionRecordedWith_original {OuterQuestion OuterReply Error : Type}
    (forward : Question input → Protocol OuterQuestion OuterReply (Except Error (Reply input)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((forward question).run oracle).value = .ok (originalReply input question)) :
    ∃ result trace, ((executionRecordedWith input forward).run oracle).value =
      .ok ⟨.ok result, trace⟩ ∧
      result.recorded = Record.record input.retained.program input.request input.count := by
  let original := Record.record input.retained.program input.request input.count
  obtain ⟨completed, returned, success⟩ := modelObservationCertifiedWith_original input forward oracle answers
  unfold executionRecordedWith
  rw [Protocol.bind_run_value, returned]
  dsimp only
  split
  next failure failed =>
    have impossible : Except.error failure = Except.ok original.observation := failed.symm.trans success
    cases impossible
  next observation succeeded =>
    obtain ⟨result, trace, value, chosen⟩ := comparisonRecordedWith_original input forward oracle answers
      (Chosen.ofExecution input completed observation succeeded)
    rw [Protocol.map_run_value, value]
    refine ⟨result, _, rfl, ?_⟩
    have recordEq := congrArg Chosen.recorded chosen
    exact recordEq.trans (recorded_unique input _ original)

/-- Original replies return the original runner and its actual retained source comparison. -/
theorem computation_original :
    ∃ result : Result input,
      ((computation input).run (originalReply input)).value = .ok result ∧
      result.recorded = Record.record input.retained.program input.request input.count := by
  let forward : Question input → Protocol (Question input) (Reply input) (Except Empty (Reply input)) :=
    fun question => Protocol.map (fun reply => .ok reply) (Protocol.query question)
  have answers (question : Question input) :
      ((forward question).run (originalReply input)).value = .ok (originalReply input question) := by
    rfl
  obtain ⟨result, trace, returned, same⟩ :=
    executionRecordedWith_original input forward (originalReply input) answers
  refine ⟨result, ?_, same⟩
  unfold computation
  rw [Protocol.map_run_value, returned]

/-- Replaying any actual combined trace returns its complete original success or typed failure. -/
theorem computation_replay (oracle : Question input → Reply input) :
    (computation input).replayExact ((computation input).run oracle).trace =
      .ok ((computation input).run oracle).value :=
  (computation input).replayExact_run oracle

/-- Changes outside the actual combined model-and-source trace preserve its complete execution. -/
theorem payload_erasure {Payload : Type} (oracle : Question input → Reply input) (payload : Payload)
    (outside : Payload → Question input → Reply input) :
    (computation input).run (Boundary.Trace.overlay
      ((computation input).run oracle).trace (outside payload)) = (computation input).run oracle :=
  (computation input).annotation_erasure oracle payload outside

end Purelib.Integration.Exponential.Program.Source.Observation.Runner.Full

end
