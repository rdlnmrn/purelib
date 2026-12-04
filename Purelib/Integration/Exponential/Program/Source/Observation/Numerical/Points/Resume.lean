module

public import Purelib.Integration.Exponential.Program.Source.Observation.Numerical.Points.Cached

/-!
# Continue an interrupted original common-point batch

The original effective point banks, certified completed prefix and pending
Gaussian state remain fixed. Only the interrupted ball is requested again;
the untouched suffix is then executed in the original order.
-/

public section

namespace Purelib.Integration.Exponential.Program.Source.Observation.Numerical.Points.Resume

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Computation.Query
open Purelib.Computation.Query.Program
open Purelib.Data.Rat
open Purelib.Integration.NumericalFrontier
open Purelib.Integration.NumericalFrontier.Common.Observation
open Purelib.Integration.NumericalFrontier.Common.Observation.Independent.Cache

variable (depth : Nat) (left : NumericalFrontier (Points.finiteProcess depth))
  (right : NumericalFrontier Horner.Real.source)
  (effectiveLeft : List (NumericalPoint (Points.finiteProcess depth)))
  (effectiveRight : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)

/-- A failure owned by the same actual effective banks and saved input banks. -/
abbrev Failure (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) :=
  Independent.Cache.Failure left right request
    (Cached.ProgressFailure depth left right effectiveLeft effectiveRight request) savedLeft savedRight

/-- The original certified batch stopped at an actual common occurrence. -/
abbrev Stopped (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) :=
  Independent.Cache.BatchStopped left right effectiveLeft effectiveRight request savedLeft savedRight
    (Cached.ProgressFailure depth left right effectiveLeft effectiveRight request)

/-- The two exact bank-selected owners at one original common occurrence. -/
abbrev Pair (index : Independent.Index left right) :=
  Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request index

set_option genInjectivity false in
/-- An originally stopped batch does not contain a pending receipt for its failed occurrence. -/
inductive Invalid where
  /-- The cached failure names an occurrence different from the batch failure. -/
  | batchIndex (cached batch : Independent.Index left right) (different : cached ≠ batch)
  /-- The checked pending view found no receipt or a different occurrence. -/
  | pending (invalid : Cached.PendingAccessFailure depth left right)

set_option genInjectivity false in
/-- One finite retry, retaining all original owners and any later stopped batch. -/
inductive Result (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) (stopped : Stopped depth left right effectiveLeft
      effectiveRight request savedLeft savedRight) where
  /-- The original failure cannot be resumed as this pending occurrence. -/
  | invalid (invalid : Invalid depth left right)
  /-- The same pending ball failed again; its updated exact receipt is retained. -/
  | pending (next : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
  /-- The resumed point succeeded and a later original occurrence stopped. -/
  | later (point : Pair depth left right effectiveLeft effectiveRight request stopped.failed)
      (next : Stopped depth left right effectiveLeft effectiveRight request stopped.reason.leftBank
        (point.2.val :: stopped.reason.rightBank))
  /-- The actual resumed point and untouched suffix assemble the original full common refinement. -/
  | completed (point : Pair depth left right effectiveLeft effectiveRight request stopped.failed)
      (suffix : Program.CertifiedBatch (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
        stopped.after)
      (common : CommonReadings left right request)
      (same : common = Independent.Cache.assemble left right effectiveLeft effectiveRight request
        (CertifiedBatch.Stopped.finish
          (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
          (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
          (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
          (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request) stopped point suffix))

/-- Assemble the retained stopped prefix, resumed point and result of the untouched suffix.

A later failure retains its returned state; a completed suffix produces the full
common reading from the original batch. -/
def finishSuffix (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (point : Pair depth left right effectiveLeft effectiveRight request stopped.failed)
    (returned : Except (CertifiedBatch.Stopped
      (Independent.Cache.originalChild left right effectiveLeft effectiveRight request) stopped.after
      (Failure depth left right effectiveLeft effectiveRight request stopped.reason.leftBank
        (point.2.val :: stopped.reason.rightBank)))
      (Program.CertifiedBatch (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
        stopped.after)) : Result depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped :=
  match returned with
  | .error later => .later point
      (CertifiedBatch.Stopped.advance
        (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request) stopped point later)
  | .ok suffix =>
      let completed := CertifiedBatch.Stopped.finish
        (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request) stopped point suffix
      .completed point suffix (Independent.Cache.assemble left right effectiveLeft effectiveRight request completed) rfl

/-- Continue a resumed common point with its untouched original suffix.

A repeated failure retains the updated pending receipt. A returned point starts
only the remaining suffix and keeps its actual point banks and stopped prefix. -/
def continueProtocolWith {OuterQuestion OuterReply : Type}
    (handler : Points.Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Points.Reply depth)))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (resumed : Except (Cached.Pending depth left right effectiveLeft effectiveRight request stopped.failed)
      (Pair depth left right effectiveLeft effectiveRight request stopped.failed)) :
    Protocol OuterQuestion OuterReply
      (Result depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped) :=
  match resumed with
  | .error next =>
      let failure := { stopped.reason with reason := .pending stopped.failed next }
      .pure (.pending { stopped with reason := failure })
  | .ok point =>
      let nextLeft := stopped.reason.leftBank
      let nextRight := point.2.val :: stopped.reason.rightBank
      (Protocol.certifiedBatchProgress
        (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request)
        (fun index points failure => Failure.prepend left right effectiveLeft effectiveRight
          request nextLeft nextRight index points failure)
        (Cached.pairProtocolWith depth left right effectiveLeft effectiveRight request handler nextLeft nextRight)
        stopped.after).map
          (finishSuffix depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped point)

/-- Resume the retained point and untouched suffix through finite mixed-source requests. -/
def computationProtocolWith {OuterQuestion OuterReply : Type}
    (handler : Points.Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Points.Reply depth)))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight) :
    Protocol OuterQuestion OuterReply
      (Result depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped) :=
  if matching : stopped.reason.failed = stopped.failed then
    match Cached.pendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed matching with
    | .error invalid => .pure (.invalid (.pending invalid))
    | .ok view =>
      let receipt := view.val
      (Cached.resumePairProtocolWith depth left right effectiveLeft effectiveRight request handler stopped.failed
        receipt).bind
          (continueProtocolWith depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
            stopped)
  else .pure (.invalid (.batchIndex stopped.reason.failed stopped.failed matching))

/-- Original replies finish the untouched suffix after any retained selected point.

The finite batch uses the saved original banks and assembles the retained
prefix, supplied point and complete original suffix. -/
theorem successfulSuffix_original {OuterQuestion OuterReply : Type}
    (handler : Points.Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Points.Reply depth)))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (point : Pair depth left right effectiveLeft effectiveRight request stopped.failed)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (Points.original depth question)) :
    let target := Independent.Cache.originalChild left right effectiveLeft effectiveRight request
    let nextLeft := stopped.reason.leftBank
    let nextRight := point.2.val :: stopped.reason.rightBank
    let suffix : Program.CertifiedBatch target stopped.after := ⟨stopped.after.map target, rfl⟩
    let finish := finishSuffix depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped point
    (((Protocol.certifiedBatchProgress target
      (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
      (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
      (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request)
      (fun index points failure => Failure.prepend left right effectiveLeft effectiveRight request
        nextLeft nextRight index points failure)
      (Cached.pairProtocolWith depth left right effectiveLeft effectiveRight request handler nextLeft nextRight)
      stopped.after).map finish).run oracle).value = finish (.ok suffix) := by
    let target := Independent.Cache.originalChild left right effectiveLeft effectiveRight request
    let nextLeft := stopped.reason.leftBank
    let nextRight := point.2.val :: stopped.reason.rightBank
    let suffix : Program.CertifiedBatch target stopped.after := ⟨stopped.after.map target, rfl⟩
    let finish := finishSuffix depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped point
    let tail := Protocol.certifiedBatchProgress target
      (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
      (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
      (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request)
      (fun index points failure => Failure.prepend left right effectiveLeft effectiveRight request
        nextLeft nextRight index points failure)
      (Cached.pairProtocolWith depth left right effectiveLeft effectiveRight request handler nextLeft nextRight)
      stopped.after
    have suffixResult : (tail.run oracle).value = .ok suffix :=
      Protocol.certifiedBatchProgress_original
          (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
          (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
          (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
          (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request)
          (fun index points failure => Failure.prepend left right effectiveLeft effectiveRight request
            stopped.reason.leftBank (point.2.val :: stopped.reason.rightBank) index points failure)
          (Cached.pairProtocolWith depth left right effectiveLeft effectiveRight request handler stopped.reason.leftBank
            (point.2.val :: stopped.reason.rightBank)) oracle
          (fun index => (⟨(Independent.Cache.leftPoint left right effectiveLeft request index).val, rfl⟩,
            ⟨(Independent.Cache.rightPoint left right effectiveRight request index).val, rfl⟩))
          (Cached.pairProtocolWith_original depth left right effectiveLeft effectiveRight request handler
            stopped.reason.leftBank (point.2.val :: stopped.reason.rightBank) · oracle answers) stopped.after
    exact (Protocol.map_run_value finish tail oracle).trans (congrArg finish suffixResult)

/-- Original replies complete the suffix from the actual resumed point. -/
theorem continueProtocolWith_original {OuterQuestion OuterReply : Type}
    (handler : Points.Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Points.Reply depth)))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (point : Pair depth left right effectiveLeft effectiveRight request stopped.failed)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (Points.original depth question)) :
    let target := Independent.Cache.originalChild left right effectiveLeft effectiveRight request
    let suffix : Program.CertifiedBatch target stopped.after := ⟨stopped.after.map target, rfl⟩
    ((continueProtocolWith depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
      stopped (.ok point)).run oracle).value =
      finishSuffix depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped point
        (.ok suffix) := by
  exact successfulSuffix_original depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
    stopped point oracle answers

/-- A resumed outcome issues no further request on failure, or the original ordered suffix on success. -/
theorem continueProtocolWith_trace {OuterQuestion OuterReply : Type}
    (handler : Points.Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Points.Reply depth)))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (resumed : Except (Cached.Pending depth left right effectiveLeft effectiveRight request stopped.failed)
      (Pair depth left right effectiveLeft effectiveRight request stopped.failed))
    (oracle : OuterQuestion → OuterReply) :
    ((continueProtocolWith depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
      stopped resumed).run oracle).trace =
      match resumed with
      | .error _ => []
      | .ok point =>
          ((Protocol.certifiedBatchProgress
            (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
            (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
            (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
            (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request)
            (fun index points failure => Failure.prepend left right effectiveLeft effectiveRight request
              stopped.reason.leftBank (point.2.val :: stopped.reason.rightBank) index points failure)
            (Cached.pairProtocolWith depth left right effectiveLeft effectiveRight request handler
              stopped.reason.leftBank (point.2.val :: stopped.reason.rightBank)) stopped.after).run oracle).trace := by
  cases resumed with
  | error _ => rfl
  | ok point => exact Protocol.map_run_trace _ _ _

/-- A successful resumed point completes the original suffix when the handler supplies original replies.

The point is the value actually returned by the resumed request, including its
retained owner and cached observations. -/
theorem computationProtocolWith_original_of_result {OuterQuestion OuterReply : Type}
    (handler : Points.Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Points.Reply depth)))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (matching : stopped.reason.failed = stopped.failed)
    (view : Cached.PendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed)
    (access : Cached.pendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed matching = .ok view)
    (oracle : OuterQuestion → OuterReply)
    (point : Pair depth left right effectiveLeft effectiveRight request stopped.failed)
    (returned : ((Cached.resumePairProtocolWith depth left right effectiveLeft effectiveRight request handler
      stopped.failed view.val).run oracle).value = .ok point)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (Points.original depth question)) :
    let target := Independent.Cache.originalChild left right effectiveLeft effectiveRight request
    let suffix : Program.CertifiedBatch target stopped.after := ⟨stopped.after.map target, rfl⟩
    ((computationProtocolWith depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
      stopped).run oracle).value =
      finishSuffix depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped point
        (.ok suffix) := by
  unfold computationProtocolWith
  rw [dite_eq_left matching, access, Protocol.bind_run_value, returned]
  exact continueProtocolWith_original depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
    stopped point oracle answers

/-- A valid pending receipt runs its actual continuation after the resumed request. -/
theorem computationProtocolWith_trace {OuterQuestion OuterReply : Type}
    (handler : Points.Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Points.Reply depth)))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (matching : stopped.reason.failed = stopped.failed)
    (view : Cached.PendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed)
    (access : Cached.pendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed matching = .ok view)
    (oracle : OuterQuestion → OuterReply) :
    let resumed := Cached.resumePairProtocolWith depth left right effectiveLeft effectiveRight request handler
      stopped.failed view.val
    ((computationProtocolWith depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
      stopped).run oracle).trace =
      (resumed.run oracle).trace ++
        ((continueProtocolWith depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
          stopped (resumed.run oracle).value).run oracle).trace := by
  unfold computationProtocolWith
  rw [dite_eq_left matching, access, Protocol.bind_run_trace]

/-- Resume through the original optional mixed-source reply interface. -/
def computation (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight) :=
  computationProtocolWith depth left right effectiveLeft effectiveRight request (fun question =>
    (Protocol.query question).map fun returned => match returned with
      | none => .error (.owner question)
      | some reply => .ok reply) savedLeft savedRight stopped

/-- Continue a returned point or pending receipt while retaining forwarded exchanges. -/
def continueRecorded {OuterQuestion OuterReply : Type}
    (forward : Points.Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Points.Reply depth))))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (resumed : Except (Cached.Pending depth left right effectiveLeft effectiveRight request stopped.failed)
      (Pair depth left right effectiveLeft effectiveRight request stopped.failed)) :
    CheckedRecording OuterQuestion OuterReply Points.Query (Option (Points.Reply depth)) Empty
      (Result depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped) :=
  match resumed with
  | .error next =>
      let failure := { stopped.reason with reason := .pending stopped.failed next }
      CheckedRecording.pure (.pending { stopped with reason := failure })
  | .ok point =>
    let nextLeft := stopped.reason.leftBank
    let nextRight := point.2.val :: stopped.reason.rightBank
    CheckedRecording.map
      (finishSuffix depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped point)
      (CheckedRecording.certifiedBatchProgress
        (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
        (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request)
        (fun index points failure => Failure.prepend left right effectiveLeft effectiveRight
          request nextLeft nextRight index points failure)
        (Cached.pairRecorded depth left right effectiveLeft effectiveRight request forward nextLeft nextRight)
        stopped.after)

/-- Resume the retained point and suffix while recording original and forwarded exchanges. -/
def computationRecorded {OuterQuestion OuterReply : Type}
    (forward : Points.Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Points.Reply depth))))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight) :
    CheckedRecording OuterQuestion OuterReply Points.Query (Option (Points.Reply depth)) Empty
      (Result depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped) :=
  if matching : stopped.reason.failed = stopped.failed then
    match Cached.pendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed matching with
    | .error invalid => CheckedRecording.pure (.invalid (.pending invalid))
    | .ok view =>
      let receipt := view.val
      CheckedRecording.bind
        (Cached.resumePairRecorded depth left right effectiveLeft effectiveRight request forward stopped.failed receipt)
        (continueRecorded depth left right effectiveLeft effectiveRight request forward savedLeft savedRight stopped)
  else CheckedRecording.pure (.invalid (.batchIndex stopped.reason.failed stopped.failed matching))

/-- The recorded continuation returns the same complete finite execution at the supplied outcome. -/
theorem continueRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Points.Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Points.Reply depth))))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (resumed : Except (Cached.Pending depth left right effectiveLeft effectiveRight request stopped.failed)
      (Pair depth left right effectiveLeft effectiveRight request stopped.failed))
    (outer : OuterQuestion → OuterReply) (inner : Points.Query → Option (Points.Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((continueRecorded depth left right effectiveLeft effectiveRight request forward savedLeft savedRight
      stopped resumed).run outer).value =
      .ok ((continueProtocolWith depth left right effectiveLeft effectiveRight request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) savedLeft savedRight stopped resumed).run inner) := by
  cases resumed with
  | error _ => rfl
  | ok point =>
      apply CheckedRecording.map_run_agreement _ _ _ outer inner
      apply CheckedRecording.certifiedBatchProgress_run
      intro index
      exact Cached.pairRecorded_run depth left right effectiveLeft effectiveRight request forward _ _ index
        outer inner answers

/-- The recorded continuation preserves the ordered trace at the supplied outcome. -/
theorem continueRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Points.Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Points.Reply depth))))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (resumed : Except (Cached.Pending depth left right effectiveLeft effectiveRight request stopped.failed)
      (Pair depth left right effectiveLeft effectiveRight request stopped.failed))
    (outer : OuterQuestion → OuterReply) (inner : Points.Query → Option (Points.Reply depth))
    (translate : Basic.Exchange Points.Query (Option (Points.Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((continueRecorded depth left right effectiveLeft effectiveRight request forward savedLeft savedRight
      stopped resumed).run outer).trace =
      ((continueProtocolWith depth left right effectiveLeft effectiveRight request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) savedLeft savedRight stopped resumed).run inner).trace.map translate := by
  cases resumed with
  | error _ => rfl
  | ok point =>
      apply CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
      apply CheckedRecording.certifiedBatchProgress_trace _ _ _ _ _ _ _ outer inner translate
      · intro index
        exact Cached.pairRecorded_run depth left right effectiveLeft effectiveRight request forward _ _ index
          outer inner answers
      · intro index
        exact Cached.pairRecorded_trace depth left right effectiveLeft effectiveRight request forward _ _ index
          outer inner translate answers traces

/-- The recorded retry retains the complete actual finite mixed-source execution. -/
theorem computationRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Points.Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Points.Reply depth))))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (outer : OuterQuestion → OuterReply) (inner : Points.Query → Option (Points.Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((computationRecorded depth left right effectiveLeft effectiveRight request forward savedLeft savedRight
      stopped).run outer).value =
      .ok ((computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped).run
        inner) := by
  unfold computationRecorded computation computationProtocolWith
  split
  next matching =>
    split
    next invalid => rfl
    next view =>
      apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner
        (Cached.resumePairRecorded_run depth left right effectiveLeft effectiveRight request forward _ _
          outer inner answers)
      exact continueRecorded_run depth left right effectiveLeft effectiveRight request forward savedLeft savedRight
        stopped _ outer inner answers
  next different => rfl

/-- The recorded retry preserves each forwarded exchange in original occurrence order. -/
theorem computationRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Points.Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Points.Reply depth))))
    (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (outer : OuterQuestion → OuterReply) (inner : Points.Query → Option (Points.Reply depth))
    (translate : Basic.Exchange Points.Query (Option (Points.Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((computationRecorded depth left right effectiveLeft effectiveRight request forward savedLeft savedRight
      stopped).run outer).trace =
      ((computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped).run
        inner).trace.map translate := by
  unfold computationRecorded computation computationProtocolWith
  split
  next matching =>
    split
    next invalid => rfl
    next view =>
      apply CheckedRecording.bind_run_trace_agreement _ _ _ _ outer inner translate
        (Cached.resumePairRecorded_run depth left right effectiveLeft effectiveRight request forward _ _
          outer inner answers)
        (Cached.resumePairRecorded_trace depth left right effectiveLeft effectiveRight request forward _ _
          outer inner translate traces)
      exact continueRecorded_trace depth left right effectiveLeft effectiveRight request forward savedLeft savedRight
        stopped _ outer inner translate answers traces
  next different => rfl

/-- Original replies resume the retained point and complete the untouched original suffix. -/
theorem computation_original (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (matching : stopped.reason.failed = stopped.failed)
    (view : Cached.PendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed)
    (access : Cached.pendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed matching = .ok view) :
    let receipt := view.val
    let point : Pair depth left right effectiveLeft effectiveRight request stopped.failed :=
      (receipt.leftPoint, ⟨(Independent.Cache.rightPoint left right effectiveRight request stopped.failed).val, rfl⟩)
    let suffix : Program.CertifiedBatch
        (Independent.Cache.originalChild left right effectiveLeft effectiveRight request) stopped.after :=
      ⟨stopped.after.map (Independent.Cache.originalChild left right effectiveLeft effectiveRight request), rfl⟩
    let batch := CertifiedBatch.Stopped.finish
      (Independent.Cache.originalChild left right effectiveLeft effectiveRight request)
      (Independent.Cache.SelectedPair left right effectiveLeft effectiveRight request)
      (Independent.Cache.returnedChild left right effectiveLeft effectiveRight request)
      (Independent.Cache.returnedChild_eq left right effectiveLeft effectiveRight request) stopped point suffix
    let common := Independent.Cache.assemble left right effectiveLeft effectiveRight request batch
    ((computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped).run
      (fun question => some (Points.original depth question))).value = .completed point suffix common rfl := by
  let handler : Points.Query → Protocol Points.Query (Option (Points.Reply depth))
      (Except Points.Failure (Points.Reply depth)) := fun question =>
    (Protocol.query question).map fun reply => match reply with
      | none => .error (.owner question)
      | some reply => .ok reply
  let oracle : Points.Query → Option (Points.Reply depth) := fun question => some (Points.original depth question)
  let point : Pair depth left right effectiveLeft effectiveRight request stopped.failed :=
    (view.val.leftPoint, ⟨(Independent.Cache.rightPoint left right effectiveRight request stopped.failed).val, rfl⟩)
  have answers : ∀ question, ((handler question).run oracle).value = .ok (Points.original depth question) :=
    fun _ => rfl
  have returned : ((Cached.resumePairProtocolWith depth left right effectiveLeft effectiveRight request handler
      stopped.failed view.val).run oracle).value = .ok point :=
    Cached.resumePairProtocolWith_original depth left right effectiveLeft effectiveRight request handler
      stopped.failed view.val oracle answers
  have complete := computationProtocolWith_original_of_result depth left right effectiveLeft effectiveRight request
    handler savedLeft savedRight stopped matching view access oracle point returned answers
  exact complete

/-- Every oracle sees exactly one retained-state ball request before the returned suffix is visited. -/
theorem computation_trace (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (matching : stopped.reason.failed = stopped.failed)
    (view : Cached.PendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed)
    (access : Cached.pendingView depth left right effectiveLeft effectiveRight request savedLeft savedRight
      stopped.reason stopped.failed matching = .ok view) (oracle : Points.Query → Option (Points.Reply depth)) :
    let receipt := view.val
    let handler := fun question : Points.Query => (Protocol.query question).map fun returned => match returned with
      | none => .error (.owner question)
      | some reply => .ok reply
    let resumed := Cached.resumePairProtocolWith depth left right effectiveLeft effectiveRight request handler
      stopped.failed receipt
    ((computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped).run
      oracle).trace =
      ((resumed.run oracle).trace ++
        ((continueProtocolWith depth left right effectiveLeft effectiveRight request handler savedLeft savedRight
          stopped (resumed.run oracle).value).run oracle).trace) ∧
      ((resumed.run oracle).trace =
        [⟨.inr (Points.tag depth left right stopped.failed, .ball receipt.next.val),
          oracle (.inr (Points.tag depth left right stopped.failed, .ball receipt.next.val))⟩]) := by
  constructor
  · exact computationProtocolWith_trace depth left right effectiveLeft effectiveRight request _ savedLeft savedRight
      stopped matching view access oracle
  · exact Cached.resumePairProtocol_trace depth left right effectiveLeft effectiveRight request stopped.failed _ oracle

/-- Changing replies outside the actual resume trace preserves the returned work and ordered operations. -/
theorem payload_erasure (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (oracle : Points.Query → Option (Points.Reply depth)) {Payload : Type} (payload : Payload)
    (outside : Payload → Points.Query → Option (Points.Reply depth)) :
    let program := computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped
    program.run (Boundary.Trace.overlay (program.run oracle).trace (outside payload)) =
      program.run oracle :=
  (computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped)
    |>.annotation_erasure oracle payload outside

/-- Exact replay preserves the original retry outcome and any later typed failure. -/
theorem replay (savedLeft : List (NumericalPoint (Points.finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (stopped : Stopped depth left right effectiveLeft effectiveRight request savedLeft savedRight)
    (oracle : Points.Query → Option (Points.Reply depth)) :
    let program := computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped
    program.replayExact (program.run oracle).trace = .ok (program.run oracle).value :=
  (computation depth left right effectiveLeft effectiveRight request savedLeft savedRight stopped)
    |>.replayExact_run oracle

end Purelib.Integration.Exponential.Program.Source.Observation.Numerical.Points.Resume

end
