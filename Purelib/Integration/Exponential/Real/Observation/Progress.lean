module

public import Purelib.Integration.Exponential.Real.Observation
import Purelib.Data.List.Map

open Purelib.Data.Rat (AccuracyRequest)
/-! # Retained partial Gaussian work for numerical history requests -/

public section

namespace Purelib.Integration.Exponential.Real.Observation.Progress

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Process
open Purelib.Computation.Query
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Integration.NumericalFrontier
open Purelib.Integration.NumericalFrontier.Continuous
open Purelib.Integration.NumericalFrontier.Continuous.Observation

/-- The exact original point decision belonging to one numerical query. -/
@[expose] def queryPoint (prepared : Preparation Horner.Real.modulus)
    (_cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Continuation.Query prepared) : Point × AccuracyRequest :=
  match query with
  | .inl entry => (preparedPoint prepared entry, prepared.pointRequest)
  | .inr (_, child) => (commonPoint child, request)

/-- The original bank-selected branch belonging to one numerical query. -/
@[expose] def queryChoice (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Continuation.Query prepared) :
    NumericalPoint.Selection Horner.Real.source (queryPoint prepared cached request query).1.val
      (queryPoint prepared cached request query).2 :=
  match query with
  | .inl entry => NumericalPoint.selectBank Horner.Real.source cached (preparedPoint prepared entry).val
      prepared.pointRequest
  | .inr (bank, child) => NumericalPoint.selectBank Horner.Real.source bank (commonPoint child).val request

/-- Failure of the selected original fresh or common point, indexed by its actual numerical query. -/
abbrev HandlerFailure (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest) (Error : Type)
    (query : Continuation.Query prepared) :=
  SelectionFailure (queryPoint prepared cached request query).1 (queryPoint prepared cached request query).2
    (queryChoice prepared cached request query) Error

/-- Check a returned tagged Gaussian operation and retain its original failure.

The point owner and requested operation are checked before returning the
dependent response; an outer failure passes through unchanged. -/
@[expose] def checkedReply {Error : Type}
    (point : Point) (invalid : Failure → Error)
    (operation : Coordinate.Observation.Request (process point).State)
    (returned : Except Error Reply) :
    Except Error (Coordinate.Observation.Response (process point) operation) :=
  match returned with
  | .error error => .error error
  | .ok tagged =>
      if owner : tagged.1 = point then
        let reply : Coordinate.Observation.Reply (process point) := owner ▸ tagged.2
        if same : reply.1 = operation then .ok (same ▸ reply.2)
        else .error (invalid (.operation point ⟨operation, reply.1, same⟩))
      else .error (invalid (.point point tagged.1 owner))

/-- Check a tagged Gaussian operation through a finite outer handler.

The actual outer failure is retained; otherwise the point owner and operation
are checked before the dependent response is returned. -/
@[expose] def checkedProtocolWith {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (operation : Coordinate.Observation.Request (process point).State) :
    Protocol OuterQuestion OuterReply (Except Error (Coordinate.Observation.Response (process point) operation)) :=
  (handler (point, operation)).map (checkedReply point invalid operation)

/-- Execute a selected point with finite checked operations and retain a partial refinement. -/
@[expose] def selectionProtocolWith {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) :
    Protocol OuterQuestion OuterReply (Except (SelectionFailure point request choice Error) choice.Reply) := by
  cases choice with
  | reuse retained same accurate => exact Protocol.pure (.ok ())
  | request previous =>
      let state := Horner.Real.originalState point.val point.property previous
      exact (Coordinate.Observation.coordinateWithProtocol (checkedProtocolWith point handler invalid)
        Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive).map fun result =>
        match result with
        | .error (.refinement error) => .error (.initial error)
        | .error (.ball refined error) => .error (.pending ⟨previous, rfl, refined, error⟩)
        | .ok next => .ok (requestReply point previous request next)

/-- Resume a selected point through the finite handler using its actual retained refinement. -/
@[expose] def resumeProtocolWith {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Error) :
    Protocol OuterQuestion OuterReply (Except (Pending point request choice Error) choice.Reply) :=
  let state := Horner.Real.originalState point.val point.property pending.previous
  (Coordinate.Observation.resumeWithProtocol (checkedProtocolWith point handler invalid)
    Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive pending.refined).map
      fun result => match result with
      | .error (.refinement error) => .error { pending with reason := error }
      | .error (.ball _ error) => .error { pending with reason := error }
      | .ok next => .ok (pending.selected.symm ▸ requestReply point pending.previous request next)

/-- Execute one numerical query through its original point decision and finite outer handler. -/
@[expose] def handlerProtocolWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Continuation.Query prepared) :
    Protocol OuterQuestion OuterReply (Except (HandlerFailure prepared cached request Error query)
      (Continuation.Reply prepared cached request)) := by
  cases query with
  | inl entry =>
      exact (selectionProtocolWith (preparedPoint prepared entry) handler invalid prepared.pointRequest
        (NumericalPoint.selectBank Horner.Real.source cached (preparedPoint prepared entry).val
          prepared.pointRequest)).map fun result => result.map fun reply =>
            .inl (freshPointReply prepared cached entry reply)
  | inr occurrence =>
      rcases occurrence with ⟨bank, child⟩
      exact (selectionProtocolWith (commonPoint child) handler invalid request
        (NumericalPoint.selectBank Horner.Real.source bank (commonPoint child).val request)).map fun result =>
          result.map fun reply => .inr ⟨bank, commonPointReply bank request child reply⟩

/-- Resume one numerical query from its actual failed point refinement using the finite handler. -/
@[expose] def resumeHandlerProtocolWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Continuation.Query prepared)
    (pending : Pending (queryPoint prepared cached request query).1 (queryPoint prepared cached request query).2
      (queryChoice prepared cached request query) Error) :
    Protocol OuterQuestion OuterReply (Except (HandlerFailure prepared cached request Error query)
      (Continuation.Reply prepared cached request)) := by
  cases query with
  | inl entry =>
      exact (resumeProtocolWith (preparedPoint prepared entry) handler invalid prepared.pointRequest
        (NumericalPoint.selectBank Horner.Real.source cached (preparedPoint prepared entry).val
          prepared.pointRequest) pending).map fun result => (result.mapError SelectionFailure.pending).map fun reply =>
            .inl (freshPointReply prepared cached entry reply)
  | inr occurrence =>
      rcases occurrence with ⟨bank, child⟩
      exact (resumeProtocolWith (commonPoint child) handler invalid request
        (NumericalPoint.selectBank Horner.Real.source bank (commonPoint child).val request) pending).map fun result =>
          (result.mapError SelectionFailure.pending).map fun reply =>
            .inr ⟨bank, commonPointReply bank request child reply⟩

/-- A successful finite numerical handler returns the original reply for its actual query.

The outer handler may fail or return arbitrary tagged data. Whenever the
selection succeeds, its retained point reply is the original one; common
queries use the bank carried by that query. -/
theorem handlerProtocolWith_success {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Continuation.Query prepared) (oracle : OuterQuestion → OuterReply)
    (reply : Continuation.Reply prepared cached request)
    (success : ((handlerProtocolWith handler invalid prepared cached request query).run oracle).value = .ok reply) :
    reply = Continuation.originalReplyAll prepared cached request query := by
  cases query with
  | inl entry =>
      unfold handlerProtocolWith at success
      rw [Protocol.map_run_value] at success
      cases selected : ((selectionProtocolWith (preparedPoint prepared entry) handler invalid prepared.pointRequest
        (NumericalPoint.selectBank Horner.Real.source cached (preparedPoint prepared entry).val
          prepared.pointRequest)).run oracle).value with
      | error error => rw [selected] at success; cases success
      | ok point =>
          rw [selected] at success
          cases success
          exact congrArg Sum.inl (freshPointReply_eq prepared cached entry point)
  | inr occurrence =>
      rcases occurrence with ⟨bank, child⟩
      unfold handlerProtocolWith at success
      rw [Protocol.map_run_value] at success
      cases selected : ((selectionProtocolWith (commonPoint child) handler invalid request
        (NumericalPoint.selectBank Horner.Real.source bank (commonPoint child).val request)).run oracle).value with
      | error error => rw [selected] at success; cases success
      | ok point =>
          rw [selected] at success
          cases success
          exact congrArg (fun data : Common.Observation.Reply bank request =>
            (Sum.inr ⟨bank, data⟩ : Continuation.Reply prepared cached request))
            (commonPointReply_eq bank request child point)

/-- A successful finite retry returns the original reply for its retained query. -/
theorem resumeHandlerProtocolWith_success {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (query : Continuation.Query prepared)
    (pending : Pending (queryPoint prepared cached request query).1 (queryPoint prepared cached request query).2
      (queryChoice prepared cached request query) Error) (oracle : OuterQuestion → OuterReply)
    (reply : Continuation.Reply prepared cached request)
    (success : ((resumeHandlerProtocolWith handler invalid prepared cached request query pending).run oracle).value =
      .ok reply) : reply = Continuation.originalReplyAll prepared cached request query := by
  cases query with
  | inl entry =>
      unfold resumeHandlerProtocolWith at success
      rw [Protocol.map_run_value] at success
      cases selected : ((resumeProtocolWith (preparedPoint prepared entry) handler invalid prepared.pointRequest
        (NumericalPoint.selectBank Horner.Real.source cached (preparedPoint prepared entry).val
          prepared.pointRequest) pending).run oracle).value with
      | error error => rw [selected] at success; cases success
      | ok point =>
          rw [selected] at success
          cases success
          exact congrArg Sum.inl (freshPointReply_eq prepared cached entry point)
  | inr occurrence =>
      rcases occurrence with ⟨bank, child⟩
      unfold resumeHandlerProtocolWith at success
      rw [Protocol.map_run_value] at success
      cases selected : ((resumeProtocolWith (commonPoint child) handler invalid request
        (NumericalPoint.selectBank Horner.Real.source bank (commonPoint child).val request) pending).run
          oracle).value with
      | error error => rw [selected] at success; cases success
      | ok point =>
          rw [selected] at success
          cases success
          exact congrArg (fun data : Common.Observation.Reply bank request =>
            (Sum.inr ⟨bank, data⟩ : Continuation.Reply prepared cached request))
            (commonPointReply_eq bank request child point)

/-- An outer transport failure is retained at the original tagged point operation. -/
theorem checkedProtocolWith_error {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (operation : Coordinate.Observation.Request (process point).State)
    (oracle : OuterQuestion → OuterReply) (error : Error)
    (failed : ((handler (point, operation)).run oracle).value = .error error) :
    ((checkedProtocolWith point handler invalid operation).run oracle).value = .error error := by
  unfold checkedProtocolWith
  rw [Protocol.map_run_value, failed]
  rfl

/-- Original tagged replies pass both owner and operation checks. -/
theorem checkedProtocolWith_original {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (operation : Coordinate.Observation.Request (process point).State)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ((checkedProtocolWith point handler invalid operation).run oracle).value =
      .ok (Coordinate.Observation.original_request (process point) operation ▸
        (Coordinate.Observation.original (process point) operation).2) := by
  unfold checkedProtocolWith
  rw [Protocol.map_run_value, answers]
  dsimp only [original, checkedReply]
  rw [dite_eq_left rfl, dite_eq_left (Coordinate.Observation.original_request (process point) operation)]

/-- Original tagged replies complete the selected finite point operation. -/
theorem selectionProtocolWith_original {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ((selectionProtocolWith point handler invalid request choice).run oracle).value =
      .ok (originalSelectionReply point request choice) := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      unfold selectionProtocolWith Coordinate.Observation.coordinateWithProtocol
      rw [Protocol.map_run_value, Protocol.bind_run_value,
        checkedProtocolWith_original _ _ _ _ _ answers]
      dsimp only [Coordinate.Observation.original, Coordinate.Observation.original_request]
      rw [Protocol.map_run_value, checkedProtocolWith_original _ _ _ _ _ answers]
      apply congrArg Except.ok
      exact selectionReply_unique _ _ _ _ _

/-- Original replies finish a retained point refinement without repeating it. -/
theorem resumeProtocolWith_original {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Error) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ((resumeProtocolWith point handler invalid request choice pending).run oracle).value =
      .ok (originalSelectionReply point request choice) := by
  unfold resumeProtocolWith
  rw [Protocol.map_run_value]
  let state : Coordinate.State (process point) (0 : Nat) Basic.Canonical.re :=
    Horner.Real.originalState point.val point.property pending.previous
  have answer := checkedProtocolWith_original point handler invalid (.ball pending.refined.val) oracle answers
  have actual := Coordinate.Observation.resumeWithProtocol_original (checkedProtocolWith point handler invalid)
    Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive pending.refined oracle answer
  let finish := fun result : Except
      (Coordinate.Observation.CoordinateFailure state request.tolerance request.positive Error)
      (Coordinate.Observation.CertifiedState Norm.Coordinates.re_sub_sq_le_basic_normSq
        state request.tolerance request.positive) =>
    match result with
    | .error (.refinement error) => Except.error { pending with reason := error }
    | .error (.ball _ error) => Except.error { pending with reason := error }
    | .ok next => Except.ok (pending.selected.symm ▸ requestReply point pending.previous request next)
  change finish (((Coordinate.Observation.resumeWithProtocol (checkedProtocolWith point handler invalid)
    Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive pending.refined).run
      oracle).value) = _
  have same := congrArg finish actual
  refine same.trans ?_
  apply congrArg Except.ok
  exact selectionReply_unique _ _ _ _ _

/-- Reusing an adequate cached point performs no outer query. -/
theorem selectionProtocolWith_reused {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (request : AccuracyRequest)
    (retained : NumericalPoint Horner.Real.source) (same : point.val = retained.point)
    (accurate : retained.reading.width < request.tolerance) (oracle : OuterQuestion → OuterReply) :
    ((selectionProtocolWith point handler invalid request (.reuse retained same accurate)).run oracle).trace = [] := rfl

/-- Resuming a pending point uses only the retained refinement's ball operation. -/
theorem resumeProtocolWith_trace {OuterQuestion OuterReply Error : Type}
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Error) (oracle : OuterQuestion → OuterReply) :
    ((resumeProtocolWith point handler invalid request choice pending).run oracle).trace =
      ((checkedProtocolWith point handler invalid (.ball pending.refined.val)).run oracle).trace := by
  unfold resumeProtocolWith
  rewrite [Protocol.map_run_trace]
  exact Coordinate.Observation.resumeWithProtocol_trace (checkedProtocolWith point handler invalid)
    Norm.Coordinates.re_sub_sq_le_basic_normSq (Horner.Real.originalState point.val point.property pending.previous)
    request.tolerance request.positive pending.refined oracle

/-- Exact replay retains a resumed point's result and actual outer trace. -/
theorem resumeProtocolWith_replay {OuterQuestion OuterReply Error : Type} [DecidableEq OuterQuestion]
    (point : Point) (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply))
    (invalid : Failure → Error) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Horner.Real.source point.val request)
    (pending : Pending point request choice Error) (oracle : OuterQuestion → OuterReply) :
    (resumeProtocolWith point handler invalid request choice pending).replayExact
        ((resumeProtocolWith point handler invalid request choice pending).run oracle).trace =
      .ok ((resumeProtocolWith point handler invalid request choice pending).run oracle).value :=
  (resumeProtocolWith point handler invalid request choice pending).replayExact_run oracle

set_option genInjectivity false in
/-- A stopped fresh mesh retains its certified cells and its actual displayed numerical prefix.

The failed occurrence and untouched suffix belong to the original ordered
entry list. Cached cells remain in the completed prefix without inventing a
displayed numerical request for them. -/
structure FreshStop (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (Error : Type) (entries : List (Entry prepared)) where
  /-- Original occurrences completed before the failed point. -/ before : List (Entry prepared)
  /-- The original occurrence whose point operation failed. -/ failed : Entry prepared
  /-- Original occurrences not yet attempted. -/ after : List (Entry prepared)
  /-- The original ordered entry list splits at the failed occurrence. -/ entries_eq :
    entries = before ++ failed :: after
  /-- The failed occurrence was not already satisfied by the original bank. -/ missing :
    NumericalPoint.findSufficient cached failed.val.start prepared.pointRequest = none
  /-- The actual completed cells, certified against their original occurrences. -/ completed :
    CachedCells prepared cached before
  /-- The actual displayed numerical requests and replies before the failure. -/ beforeTrace :
    Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request)
  /-- The point failure belongs to the exact failed numerical occurrence. -/ reason :
    HandlerFailure prepared cached request Error (.inl failed)

/-- Retain an actual fresh cell and its displayed exchanges before a later stop. -/
@[expose] def FreshStop.prepend {OuterError : Type}
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (entry : Entry prepared) (point : CachedPoint prepared cached entry)
    (trace : Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request))
    (remaining : List (Entry prepared)) (stopped : FreshStop prepared cached request OuterError remaining) :
    FreshStop prepared cached request OuterError (entry :: remaining) :=
  ⟨entry :: stopped.before, stopped.failed, stopped.after, congrArg (List.cons entry) stopped.entries_eq,
    stopped.missing,
    prependCell prepared cached entry stopped.before point stopped.completed, trace ++ stopped.beforeTrace,
    stopped.reason⟩

/-- Retain one actual fresh cell before a completed or stopped suffix. -/
@[expose] def FreshStop.prependResult {OuterError : Type}
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (entry : Entry prepared) (point : CachedPoint prepared cached entry)
    (trace : Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request))
    (remaining : List (Entry prepared))
    (tail : Except (FreshStop prepared cached request OuterError remaining)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CachedCells prepared cached remaining))) :
    Except (FreshStop prepared cached request OuterError (entry :: remaining))
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CachedCells prepared cached (entry :: remaining))) :=
  match tail with
  | .error stopped => .error (stopped.prepend prepared cached request entry point trace remaining)
  | .ok completed => .ok ⟨prependCell prepared cached entry remaining point completed.value,
      trace ++ completed.trace⟩

/-- Observe the original fresh mesh with finite point operations and retained progress.

An adequate cached point emits no numerical request. A miss retains the actual
returned point and displayed exchange; a failure retains its exact occurrence,
completed cells, displayed prefix and untouched suffix. -/
@[expose] def freshProtocolWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) : (entries : List (Entry prepared)) → Protocol OuterQuestion OuterReply
      (Except (FreshStop prepared cached request Error entries)
        (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
          (CachedCells prepared cached entries)))
  | [] => Protocol.pure (.ok ⟨⟨[], rfl⟩, []⟩)
  | entry :: remaining =>
      match found : NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest with
      | some _ =>
          let point : CachedPoint prepared cached entry := ⟨(prepared.cachedStart cached entry).val, rfl⟩
          (freshProtocolWith handler invalid prepared cached request remaining).map
            (FreshStop.prependResult prepared cached request entry point [] remaining)
      | none =>
          let point := preparedPoint prepared entry
          let choice := NumericalPoint.selectBank Horner.Real.source cached point.val prepared.pointRequest
          (selectionProtocolWith point handler invalid prepared.pointRequest choice).bind fun returned =>
            match returned with
            | .error failure => Protocol.pure (.error ⟨[], entry, remaining, rfl, found, ⟨[], rfl⟩, [], failure⟩)
            | .ok reply =>
                let observed := freshPointReply prepared cached entry reply
                let trace : Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request) :=
                  [⟨.inl entry, .inl observed⟩]
                (freshProtocolWith handler invalid prepared cached request remaining).map
                  (FreshStop.prependResult prepared cached request entry observed.point trace remaining)

/-- Concatenate actual certified fresh cells without rebuilding either prefix. -/
@[expose] def appendFreshCells (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (before after : List (Entry prepared))
    (first : CachedCells prepared cached before) (second : CachedCells prepared cached after) :
    CachedCells prepared cached (before ++ after) :=
  ⟨first.val ++ second.val, (congrArg₂ List.append first.property second.property).trans
    (Purelib.Data.List.Map.map_append _ before after).symm⟩

/-- A later fresh failure retains the original completed cells and their actual exchanges. -/
@[expose] def FreshStop.advance {Error : Type}
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) {entries : List (Entry prepared)}
    (stopped : FreshStop prepared cached request Error entries)
    (point : CachedPoint prepared cached stopped.failed)
    (exchange : Basic.Exchange (Continuation.Query prepared) (Continuation.Reply prepared cached request))
    (later : FreshStop prepared cached request Error stopped.after) :
    FreshStop prepared cached request Error entries := by
  have suffix := congrArg (fun tail : List (Entry prepared) => stopped.before ++ stopped.failed :: tail)
    later.entries_eq
  have grouped := (List.append_assoc stopped.before (stopped.failed :: later.before)
    (later.failed :: later.after)).symm
  exact ⟨stopped.before ++ stopped.failed :: later.before, later.failed, later.after,
    stopped.entries_eq.trans (suffix.trans grouped), later.missing,
    appendFreshCells prepared cached stopped.before (stopped.failed :: later.before) stopped.completed
      (prependCell prepared cached stopped.failed later.before point later.completed),
    stopped.beforeTrace ++ exchange :: later.beforeTrace, later.reason⟩

/-- Resume the actual failed fresh point and then only its untouched suffix.

A pending failure reuses the retained refinement. On a later failure, the
original completed cells and displayed exchanges precede the actual retry and
the newly completed suffix; success returns the same retained prefix. -/
@[expose] def resumeFreshProtocolWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) {entries : List (Entry prepared)}
    (stopped : FreshStop prepared cached request Error entries) :
    Protocol OuterQuestion OuterReply (Except (FreshStop prepared cached request Error entries)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CachedCells prepared cached entries))) :=
  let point := preparedPoint prepared stopped.failed
  let choice := NumericalPoint.selectBank Horner.Real.source cached point.val prepared.pointRequest
  let retry : Protocol OuterQuestion OuterReply
      (Except (SelectionFailure point prepared.pointRequest choice Error) choice.Reply) := match stopped.reason with
    | .initial _ => selectionProtocolWith point handler invalid prepared.pointRequest choice
    | .pending pending => (resumeProtocolWith point handler invalid prepared.pointRequest choice pending).map
        (fun result => result.mapError SelectionFailure.pending)
  retry.bind fun returned => match returned with
  | .error failure => Protocol.pure (.error { stopped with reason := failure })
  | .ok reply =>
      let observed := freshPointReply prepared cached stopped.failed reply
      let exchange : Basic.Exchange (Continuation.Query prepared) (Continuation.Reply prepared cached request) :=
        ⟨.inl stopped.failed, .inl observed⟩
      (freshProtocolWith handler invalid prepared cached request stopped.after).map fun tail => match tail with
      | .error later => .error (stopped.advance prepared cached request observed.point exchange later)
      | .ok completed =>
          let cells := appendFreshCells prepared cached stopped.before (stopped.failed :: stopped.after)
            stopped.completed (prependCell prepared cached stopped.failed stopped.after observed.point completed.value)
          .ok ⟨stopped.entries_eq.symm ▸ cells, stopped.beforeTrace ++ exchange :: completed.trace⟩

/-- The original common-child occurrences belonging to a returned fresh result. -/
abbrev CommonEntry (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition) :=
  Common.Observation.Entry previous fresh.val.frontier refinement

/-- Ordered common children of the actual fresh result and its original bank. -/
abbrev CommonBatch (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (entries : List (CommonEntry previous cached request fresh refinement)) :=
  Common.Observation.Batch commonBank previous fresh.val.frontier request
    refinement entries

/-- The original point request for one common-child occurrence. -/
@[expose] def commonEntryQuery (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (entry : CommonEntry previous cached request fresh refinement) :=
  Common.Observation.entryQuery refinement entry

set_option genInjectivity false in
/-- A stopped common refinement retains its actual fresh owner, ordered prefix and failed point. -/
structure CommonStop (prepared : Preparation Horner.Real.modulus)
    (previous : NumericalFrontier Horner.Real.source) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (Error : Type) (entries : List (CommonEntry previous cached request fresh refinement)) where
  /-- Original common-child occurrences completed before the failure. -/ before :
    List (CommonEntry previous cached request fresh refinement)
  /-- Original occurrence whose point operation failed. -/ failed : CommonEntry previous cached request fresh refinement
  /-- Original common-child occurrences not yet attempted. -/ after :
    List (CommonEntry previous cached request fresh refinement)
  /-- The retained occurrence list splits at the failed child. -/ entries_eq : entries = before ++ failed :: after
  /-- The failed child was not satisfied by the actual common bank. -/ missing :
    NumericalPoint.findSufficient commonBank
      failed.val.child.start request = none
  /-- Actual completed common children, certified for their original parents and occurrences. -/ completed :
    CommonBatch previous cached request fresh refinement commonBank before
  /-- Numerical requests and replies actually displayed before the failed child. -/ beforeTrace :
    Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request)
  /-- The point failure retains the exact bank-bearing failed request. -/ reason :
    HandlerFailure prepared cached request Error
      (.inr (commonBank, commonEntryQuery previous cached request fresh refinement failed))

/-- Retain one returned common child and its exchanges before a stopped or completed suffix. -/
@[expose] def CommonStop.prependResult {Error : Type}
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (entry : CommonEntry previous cached request fresh refinement)
    (selected : Common.Observation.Selected commonBank request
      (commonEntryQuery previous cached request fresh refinement entry))
    (trace : Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request))
    (remaining : List (CommonEntry previous cached request fresh refinement))
    (tail : Except (CommonStop prepared previous cached request fresh refinement commonBank Error remaining)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CommonBatch previous cached request fresh refinement commonBank remaining))) :
    Except (CommonStop prepared previous cached request fresh refinement commonBank Error (entry :: remaining))
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CommonBatch previous cached request fresh refinement commonBank (entry :: remaining))) :=
  let bank := commonBank
  match tail with
  | .error stopped => .error ⟨entry :: stopped.before, stopped.failed, stopped.after,
      congrArg (List.cons entry) stopped.entries_eq, stopped.missing,
      Common.Observation.prepend bank previous fresh.val.frontier request refinement entry stopped.before
        selected stopped.completed, trace ++ stopped.beforeTrace, stopped.reason⟩
  | .ok completed => .ok ⟨Common.Observation.prepend bank previous fresh.val.frontier request refinement
      entry remaining selected completed.value, trace ++ completed.trace⟩

/-- Observe the actual common refinement in occurrence order through finite point operations. -/
@[expose] def commonProtocolWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source)) :
    (entries : List (CommonEntry previous cached request fresh refinement)) → Protocol OuterQuestion OuterReply
      (Except (CommonStop prepared previous cached request fresh refinement commonBank Error entries)
        (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
          (CommonBatch previous cached request fresh refinement commonBank entries)))
  | [] => Protocol.pure (.ok ⟨⟨[], rfl⟩, []⟩)
  | entry :: remaining =>
      let bank := commonBank
      let query := commonEntryQuery previous cached request fresh refinement entry
      match found : NumericalPoint.findSufficient bank entry.val.child.start request with
      | some _ =>
          let selected : Common.Observation.Selected bank request query :=
            (Common.Observation.originalReply bank request query).point
          (commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
            remaining).map (CommonStop.prependResult prepared previous cached request fresh refinement commonBank
              entry selected [] remaining)
      | none =>
          let point := commonPoint query
          let choice := NumericalPoint.selectBank Horner.Real.source bank point.val request
          (selectionProtocolWith point handler invalid request choice).bind fun returned => match returned with
          | .error failure => Protocol.pure (.error ⟨[], entry, remaining, rfl, found, ⟨[], rfl⟩, [], failure⟩)
          | .ok reply =>
              let observed := commonPointReply bank request query reply
              let trace : Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request) :=
                [⟨.inr (bank, query), .inr ⟨bank, observed⟩⟩]
              (commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
                remaining).map (CommonStop.prependResult prepared previous cached request fresh refinement commonBank
                  entry observed.point trace remaining)

/-- Original tagged replies complete every fresh mesh occurrence. -/
theorem freshProtocolWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (entries : List (Entry prepared)) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((freshProtocolWith handler invalid prepared cached request entries).run oracle).value =
      .ok completed := by
  induction entries with
  | nil => exact ⟨_, rfl⟩
  | cons entry remaining induction =>
      obtain ⟨tail, tailEq⟩ := induction
      rw [freshProtocolWith]
      split
      next retained found =>
        rw [Protocol.map_run_value, tailEq]
        exact ⟨_, rfl⟩
      next found =>
        rw [Protocol.bind_run_value, selectionProtocolWith_original _ _ _ _ _ _ answers,
          Protocol.map_run_value, tailEq]
        exact ⟨_, rfl⟩

/-- The ordered original fresh-mesh requests and replies not supplied by the saved bank. -/
@[expose] def originalFreshTrace (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest) :
    List (Entry prepared) → Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request)
  | [] => []
  | entry :: remaining =>
      match NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest with
      | some _ => originalFreshTrace prepared cached request remaining
      | none => ⟨.inl entry, .inl (originalCachedReply prepared cached entry)⟩ ::
          originalFreshTrace prepared cached request remaining

/-- Original fresh exchanges compose in occurrence order. -/
theorem originalFreshTrace_append (prepared : Preparation Horner.Real.modulus)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (first second : List (Entry prepared)) :
    originalFreshTrace prepared cached request (first ++ second) =
      originalFreshTrace prepared cached request first ++ originalFreshTrace prepared cached request second := by
  induction first with
  | nil => rfl
  | cons entry remaining induction =>
      cases found : NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest with
      | none =>
          simp only [List.cons_append, originalFreshTrace, found, induction, -eq_self, -iff_self]
          rfl
      | some retained =>
          simp only [List.cons_append, originalFreshTrace, found, induction, -eq_self, -iff_self]
          rfl

/-- Actual fresh traversal prefixes contain exactly the original exchanges for their completed occurrences.

This applies to both a completed traversal and a stop produced by the traversal,
even when the outer handler fails or returns arbitrary tagged replies. -/
theorem freshProtocolWith_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (entries : List (Entry prepared)) (oracle : OuterQuestion → OuterReply)
    (result : Except (FreshStop prepared cached request Error entries)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CachedCells prepared cached entries)))
    (returned : ((freshProtocolWith handler invalid prepared cached request entries).run oracle).value = result) :
    match result with
    | .error stopped => stopped.beforeTrace = originalFreshTrace prepared cached request stopped.before
    | .ok completed => completed.trace = originalFreshTrace prepared cached request entries := by
  induction entries with
  | nil =>
      change Except.ok ⟨⟨[], rfl⟩, []⟩ = result at returned
      cases returned
      rfl
  | cons entry remaining induction =>
      rw [freshProtocolWith] at returned
      split at returned
      next retained found =>
        rw [Protocol.map_run_value] at returned
        cases tail : ((freshProtocolWith handler invalid prepared cached request remaining).run oracle).value with
        | error stopped =>
            have ih := induction (.error stopped) tail
            rw [tail] at returned
            cases returned
            change stopped.beforeTrace = originalFreshTrace prepared cached request (entry :: stopped.before)
            rw [originalFreshTrace, found]
            exact ih
        | ok completed =>
            have ih := induction (.ok completed) tail
            rw [tail] at returned
            cases returned
            change completed.trace = originalFreshTrace prepared cached request (entry :: remaining)
            rw [originalFreshTrace, found]
            exact ih
      next found =>
        rw [Protocol.bind_run_value] at returned
        cases selected : ((selectionProtocolWith (preparedPoint prepared entry) handler invalid
            prepared.pointRequest (NumericalPoint.selectBank Horner.Real.source cached
              (preparedPoint prepared entry).val prepared.pointRequest)).run oracle).value with
        | error failure =>
            rw [selected] at returned
            cases returned
            rfl
        | ok reply =>
            rw [selected, Protocol.map_run_value] at returned
            cases tail : ((freshProtocolWith handler invalid prepared cached request remaining).run oracle).value with
            | error stopped =>
                have ih := induction (.error stopped) tail
                rw [tail] at returned
                cases returned
                simp only [FreshStop.prependResult, FreshStop.prepend, List.singleton_append,
                  originalFreshTrace, found, ih, -eq_self, -iff_self]
                erw [freshPointReply_eq prepared cached entry reply]
            | ok completed =>
                have ih := induction (.ok completed) tail
                rw [tail] at returned
                cases returned
                simp only [FreshStop.prependResult, List.singleton_append, originalFreshTrace, found,
                  ih, -eq_self, -iff_self]
                erw [freshPointReply_eq prepared cached entry reply]

/-- Original replies retain every uncached fresh occurrence and its complete reply in order. -/
theorem freshProtocolWith_original_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (entries : List (Entry prepared)) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question))
    (completed : Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
      (CachedCells prepared cached entries))
    (returned : ((freshProtocolWith handler invalid prepared cached request entries).run oracle).value =
      .ok completed) :
    completed.trace = originalFreshTrace prepared cached request entries := by
  induction entries with
  | nil =>
      change Except.ok ⟨⟨[], rfl⟩, []⟩ = .ok completed at returned
      cases returned
      rfl
  | cons entry remaining induction =>
      obtain ⟨tail, tailEq⟩ :=
        freshProtocolWith_original handler invalid prepared cached request remaining oracle answers
      have tailTrace := induction tail tailEq
      rw [freshProtocolWith] at returned
      split at returned
      next retained found =>
          rw [Protocol.map_run_value, tailEq] at returned
          cases returned
          change tail.trace = originalFreshTrace prepared cached request (entry :: remaining)
          rw [originalFreshTrace, found]
          exact tailTrace
      next found =>
          rw [Protocol.bind_run_value,
            selectionProtocolWith_original _ _ _ _ _ _ answers, Protocol.map_run_value, tailEq] at returned
          cases returned
          simp only [List.singleton_append]
          erw [freshPointReply_eq, tailTrace]
          rw [originalFreshTrace, found]

/-- Original replies resume a fresh stop with its actual prefix and remaining exchanges. -/
theorem resumeFreshProtocolWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) {entries : List (Entry prepared)}
    (stopped : FreshStop prepared cached request Error entries) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((resumeFreshProtocolWith handler invalid prepared cached request stopped).run oracle).value =
      .ok completed ∧ completed.trace = stopped.beforeTrace ++
        ⟨.inl stopped.failed, .inl (originalCachedReply prepared cached stopped.failed)⟩ ::
          originalFreshTrace prepared cached request stopped.after := by
  let point := preparedPoint prepared stopped.failed
  let choice := NumericalPoint.selectBank Horner.Real.source cached point.val prepared.pointRequest
  let retry : Protocol OuterQuestion OuterReply
      (Except (SelectionFailure point prepared.pointRequest choice Error) choice.Reply) :=
    match stopped.reason with
    | .initial _ => selectionProtocolWith point handler invalid prepared.pointRequest choice
    | .pending pending => (resumeProtocolWith point handler invalid prepared.pointRequest choice pending).map
        (fun result => result.mapError SelectionFailure.pending)
  have retryReturned : (retry.run oracle).value = .ok (originalSelectionReply point prepared.pointRequest choice) := by
    dsimp only [retry]
    cases stopped.reason with
    | initial error =>
        exact selectionProtocolWith_original point handler invalid prepared.pointRequest choice oracle answers
    | pending pending =>
        rw [Protocol.map_run_value, resumeProtocolWith_original point handler invalid prepared.pointRequest choice
          pending oracle answers]
        rfl
  obtain ⟨tail, tailReturned⟩ := freshProtocolWith_original handler invalid prepared cached request stopped.after
    oracle answers
  have tailTrace := freshProtocolWith_original_trace handler invalid prepared cached request stopped.after
    oracle answers tail tailReturned
  let observed := freshPointReply prepared cached stopped.failed (originalSelectionReply point prepared.pointRequest
    choice)
  let cells := appendFreshCells prepared cached stopped.before (stopped.failed :: stopped.after) stopped.completed
    (prependCell prepared cached stopped.failed stopped.after observed.point tail.value)
  let exchange : Basic.Exchange (Continuation.Query prepared) (Continuation.Reply prepared cached request) :=
    ⟨.inl stopped.failed, .inl observed⟩
  refine ⟨⟨stopped.entries_eq.symm ▸ cells, stopped.beforeTrace ++ exchange :: tail.trace⟩, ?_, ?_⟩
  · unfold resumeFreshProtocolWith
    rw [Protocol.bind_run_value, retryReturned, Protocol.map_run_value, tailReturned]
  · change stopped.beforeTrace ++ exchange :: tail.trace = _
    dsimp only [exchange, observed]
    erw [freshPointReply_eq, tailTrace]

/-- An actual fresh retry preserves an original prefix through failure or completion.

The input prefix is explicit because an independently supplied stop can carry
an arbitrary trace. A later stop appends the retried occurrence and the actual
completed suffix in their original order. -/
theorem resumeFreshProtocolWith_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) {entries : List (Entry prepared)}
    (stopped : FreshStop prepared cached request Error entries)
    (prior : stopped.beforeTrace = originalFreshTrace prepared cached request stopped.before)
    (oracle : OuterQuestion → OuterReply)
    (result : Except (FreshStop prepared cached request Error entries)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CachedCells prepared cached entries)))
    (returned : ((resumeFreshProtocolWith handler invalid prepared cached request stopped).run oracle).value =
      result) :
    match result with
    | .error later => later.beforeTrace = originalFreshTrace prepared cached request later.before
    | .ok completed => completed.trace = originalFreshTrace prepared cached request entries := by
  let point := preparedPoint prepared stopped.failed
  let choice := NumericalPoint.selectBank Horner.Real.source cached point.val prepared.pointRequest
  let retry : Protocol OuterQuestion OuterReply
      (Except (SelectionFailure point prepared.pointRequest choice Error) choice.Reply) :=
    match stopped.reason with
    | .initial _ => selectionProtocolWith point handler invalid prepared.pointRequest choice
    | .pending pending => (resumeProtocolWith point handler invalid prepared.pointRequest choice pending).map
        (fun value => value.mapError SelectionFailure.pending)
  unfold resumeFreshProtocolWith at returned
  change ((retry.bind _).run oracle).value = result at returned
  rw [Protocol.bind_run_value] at returned
  cases retried : (retry.run oracle).value with
  | error failure =>
      rw [retried] at returned
      cases returned
      exact prior
  | ok reply =>
      rw [retried, Protocol.map_run_value] at returned
      cases tail : ((freshProtocolWith handler invalid prepared cached request stopped.after).run oracle).value with
      | error later =>
          have traceLaw := freshProtocolWith_trace handler invalid prepared cached request stopped.after oracle
            (.error later) tail
          rw [tail] at returned
          cases returned
          change stopped.beforeTrace ++
              ⟨.inl stopped.failed, .inl (freshPointReply prepared cached stopped.failed reply)⟩ :: later.beforeTrace =
            originalFreshTrace prepared cached request (stopped.before ++ stopped.failed :: later.before)
          rewrite [prior, traceLaw, originalFreshTrace_append, originalFreshTrace, stopped.missing]
          erw [freshPointReply_eq prepared cached stopped.failed reply]
      | ok completed =>
          have traceLaw := freshProtocolWith_trace handler invalid prepared cached request stopped.after oracle
            (.ok completed) tail
          rw [tail] at returned
          cases returned
          change stopped.beforeTrace ++
              ⟨.inl stopped.failed, .inl (freshPointReply prepared cached stopped.failed reply)⟩ :: completed.trace =
            originalFreshTrace prepared cached request entries
          rewrite [prior, traceLaw]
          rewrite (config := {transparency := .default}) [freshPointReply_eq prepared cached stopped.failed reply]
          conv_rhs => rw [stopped.entries_eq, originalFreshTrace_append, originalFreshTrace, stopped.missing]

/-- Original tagged replies complete every common-child occurrence. -/
theorem commonProtocolWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (entries : List (CommonEntry previous cached request fresh refinement)) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
      entries).run oracle).value = .ok completed := by
  induction entries with
  | nil => exact ⟨_, rfl⟩
  | cons entry remaining induction =>
      obtain ⟨tail, tailEq⟩ := induction
      rw [commonProtocolWith]
      dsimp only
      split
      next retained found =>
        rw [Protocol.map_run_value, tailEq]
        exact ⟨_, rfl⟩
      next found =>
        rw [Protocol.bind_run_value, selectionProtocolWith_original _ _ _ _ _ _ answers,
          Protocol.map_run_value, tailEq]
        exact ⟨_, rfl⟩

/-- The ordered original common-child requests and replies not supplied by their actual bank. -/
@[expose] def originalCommonTrace (prepared : Preparation Horner.Real.modulus)
    (previous : NumericalFrontier Horner.Real.source) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source)) :
    List (CommonEntry previous cached request fresh refinement) →
      Basic.Trace (Continuation.Query prepared) (Continuation.Reply prepared cached request)
  | [] => []
  | entry :: remaining =>
      match NumericalPoint.findSufficient commonBank entry.val.child.start request with
      | some _ => originalCommonTrace prepared previous cached request fresh refinement commonBank remaining
      | none =>
          let query := commonEntryQuery previous cached request fresh refinement entry
          ⟨.inr (commonBank, query), .inr ⟨commonBank, Common.Observation.originalReply commonBank request query⟩⟩ ::
            originalCommonTrace prepared previous cached request fresh refinement commonBank remaining

/-- Original common-child exchanges compose in occurrence order. -/
theorem originalCommonTrace_append (prepared : Preparation Horner.Real.modulus)
    (previous : NumericalFrontier Horner.Real.source) (cached : List (NumericalPoint Horner.Real.source))
    (request : AccuracyRequest) (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (first second : List (CommonEntry previous cached request fresh refinement)) :
    originalCommonTrace prepared previous cached request fresh refinement commonBank (first ++ second) =
      originalCommonTrace prepared previous cached request fresh refinement commonBank first ++
        originalCommonTrace prepared previous cached request fresh refinement commonBank second := by
  induction first with
  | nil => rfl
  | cons entry remaining induction =>
      cases found : NumericalPoint.findSufficient commonBank entry.val.child.start request with
      | none =>
          simp only [List.cons_append, originalCommonTrace, found, induction, -eq_self, -iff_self]
          rfl
      | some retained =>
          simp only [List.cons_append, originalCommonTrace, found, induction, -eq_self, -iff_self]
          rfl

/-- Actual common traversal prefixes contain the original exchanges for their completed children.

The completed trace or stopped prefix records the actual bank and occurrence
order, independently of whether later outer operations succeed. -/
theorem commonProtocolWith_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (entries : List (CommonEntry previous cached request fresh refinement)) (oracle : OuterQuestion → OuterReply)
    (result : Except (CommonStop prepared previous cached request fresh refinement commonBank Error entries)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CommonBatch previous cached request fresh refinement commonBank entries)))
    (returned : ((commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
      entries).run oracle).value = result) :
    match result with
    | .error stopped => stopped.beforeTrace =
        originalCommonTrace prepared previous cached request fresh refinement commonBank stopped.before
    | .ok completed => completed.trace =
        originalCommonTrace prepared previous cached request fresh refinement commonBank entries := by
  induction entries with
  | nil =>
      change Except.ok ⟨⟨[], rfl⟩, []⟩ = result at returned
      cases returned
      rfl
  | cons entry remaining induction =>
      rw [commonProtocolWith] at returned
      dsimp only at returned
      split at returned
      next retained found =>
        rw [Protocol.map_run_value] at returned
        cases tail : ((commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
            remaining).run oracle).value with
        | error stopped =>
            have ih := induction (.error stopped) tail
            rw [tail] at returned
            cases returned
            change stopped.beforeTrace =
              originalCommonTrace prepared previous cached request fresh refinement commonBank (entry :: stopped.before)
            rw [originalCommonTrace, found]
            exact ih
        | ok completed =>
            have ih := induction (.ok completed) tail
            rw [tail] at returned
            cases returned
            change completed.trace =
              originalCommonTrace prepared previous cached request fresh refinement commonBank (entry :: remaining)
            rw [originalCommonTrace, found]
            exact ih
      next found =>
        rw [Protocol.bind_run_value] at returned
        cases selected : ((selectionProtocolWith
            (commonPoint (commonEntryQuery previous cached request fresh refinement entry)) handler invalid request
            (NumericalPoint.selectBank Horner.Real.source commonBank
              (commonPoint (commonEntryQuery previous cached request fresh refinement entry)).val request)).run
                oracle).value with
        | error failure =>
            rw [selected] at returned
            cases returned
            rfl
        | ok reply =>
            rw [selected, Protocol.map_run_value] at returned
            cases tail : ((commonProtocolWith handler invalid prepared previous cached request fresh refinement
                commonBank remaining).run oracle).value with
            | error stopped =>
                have ih := induction (.error stopped) tail
                rw [tail] at returned
                cases returned
                simp only [CommonStop.prependResult, List.singleton_append, originalCommonTrace, found,
                  ih, -eq_self, -iff_self]
                erw [commonPointReply_eq commonBank request
                  (commonEntryQuery previous cached request fresh refinement entry) reply]
            | ok completed =>
                have ih := induction (.ok completed) tail
                rw [tail] at returned
                cases returned
                simp only [CommonStop.prependResult, List.singleton_append, originalCommonTrace, found,
                  ih, -eq_self, -iff_self]
                erw [commonPointReply_eq commonBank request
                  (commonEntryQuery previous cached request fresh refinement entry) reply]

/-- Original replies retain every uncached common child, its original bank and complete reply in order. -/
theorem commonProtocolWith_original_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (entries : List (CommonEntry previous cached request fresh refinement)) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question))
    (completed : Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
      (CommonBatch previous cached request fresh refinement commonBank entries))
    (returned : ((commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
      entries).run oracle).value = .ok completed) :
    completed.trace = originalCommonTrace prepared previous cached request fresh refinement commonBank entries := by
  induction entries with
  | nil =>
      change Except.ok ⟨⟨[], rfl⟩, []⟩ = .ok completed at returned
      cases returned
      rfl
  | cons entry remaining induction =>
      obtain ⟨tail, tailEq⟩ := commonProtocolWith_original handler invalid prepared previous cached request fresh
        refinement commonBank remaining oracle answers
      have tailTrace := induction tail tailEq
      rw [commonProtocolWith] at returned
      dsimp only at returned
      split at returned
      next retained found =>
          rw [Protocol.map_run_value, tailEq] at returned
          cases returned
          change tail.trace = originalCommonTrace prepared previous cached request fresh refinement commonBank
            (entry :: remaining)
          rw [originalCommonTrace, found]
          exact tailTrace
      next found =>
          rw [Protocol.bind_run_value, selectionProtocolWith_original _ _ _ _ _ _ answers,
            Protocol.map_run_value, tailEq] at returned
          cases returned
          simp only [List.singleton_append]
          erw [commonPointReply_eq, tailTrace]
          rw [originalCommonTrace, found]

/-- Concatenate certified common-child prefixes without rebuilding their readings. -/
@[expose] def appendCommonBatch (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (before after : List (CommonEntry previous cached request fresh refinement))
    (first : CommonBatch previous cached request fresh refinement commonBank before)
    (second : CommonBatch previous cached request fresh refinement commonBank after) :
    CommonBatch previous cached request fresh refinement commonBank (before ++ after) :=
  ⟨first.val ++ second.val, (congrArg₂ List.append first.property second.property).trans
    (Purelib.Data.List.Map.map_append _ before after).symm⟩

/-- Advance a common stop to a later failed original child. -/
@[expose] def CommonStop.advance {Error : Type}
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    {entries : List (CommonEntry previous cached request fresh refinement)}
    (stopped : CommonStop prepared previous cached request fresh refinement commonBank Error entries)
    (selected : Common.Observation.Selected commonBank request
      (commonEntryQuery previous cached request fresh refinement stopped.failed))
    (exchange : Basic.Exchange (Continuation.Query prepared) (Continuation.Reply prepared cached request))
    (later : CommonStop prepared previous cached request fresh refinement commonBank Error stopped.after) :
    CommonStop prepared previous cached request fresh refinement commonBank Error entries := by
  have suffix := congrArg (fun tail : List (CommonEntry previous cached request fresh refinement) =>
    stopped.before ++ stopped.failed :: tail) later.entries_eq
  have grouped := (List.append_assoc stopped.before (stopped.failed :: later.before)
    (later.failed :: later.after)).symm
  let bank := commonBank
  exact ⟨stopped.before ++ stopped.failed :: later.before, later.failed, later.after,
    stopped.entries_eq.trans (suffix.trans grouped), later.missing,
    appendCommonBatch previous cached request fresh refinement commonBank stopped.before
      (stopped.failed :: later.before) stopped.completed
      (Common.Observation.prepend bank previous fresh.val.frontier request refinement stopped.failed later.before
        selected later.completed), stopped.beforeTrace ++ exchange :: later.beforeTrace, later.reason⟩

/-- Resume the failed common point and continue only its original untouched suffix. -/
@[expose] def resumeCommonProtocolWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    {entries : List (CommonEntry previous cached request fresh refinement)}
    (stopped : CommonStop prepared previous cached request fresh refinement commonBank Error entries) :
    Protocol OuterQuestion OuterReply
      (Except (CommonStop prepared previous cached request fresh refinement commonBank Error entries)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CommonBatch previous cached request fresh refinement commonBank entries))) :=
  let bank := commonBank
  let query := commonEntryQuery previous cached request fresh refinement stopped.failed
  let point := commonPoint query
  let choice := NumericalPoint.selectBank Horner.Real.source bank point.val request
  let retry : Protocol OuterQuestion OuterReply (Except (SelectionFailure point request choice Error) choice.Reply) :=
    match stopped.reason with
    | .initial _ => selectionProtocolWith point handler invalid request choice
    | .pending pending => (resumeProtocolWith point handler invalid request choice pending).map
        (fun result => result.mapError SelectionFailure.pending)
  retry.bind fun returned => match returned with
  | .error failure => Protocol.pure (.error { stopped with reason := failure })
  | .ok reply =>
      let observed := commonPointReply bank request query reply
      let exchange : Basic.Exchange (Continuation.Query prepared) (Continuation.Reply prepared cached request) :=
        ⟨.inr (bank, query), .inr ⟨bank, observed⟩⟩
      (commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
        stopped.after).map fun tail =>
        match tail with
        | .error later => .error (stopped.advance prepared previous cached request fresh refinement commonBank
            observed.point exchange later)
        | .ok completed =>
            let children := appendCommonBatch previous cached request fresh refinement commonBank stopped.before
              (stopped.failed :: stopped.after) stopped.completed
              (Common.Observation.prepend bank previous fresh.val.frontier request refinement stopped.failed
                stopped.after observed.point completed.value)
            .ok ⟨stopped.entries_eq.symm ▸ children, stopped.beforeTrace ++ exchange :: completed.trace⟩

/-- Original replies resume a common stop with its actual bank, prefix and remaining exchanges. -/
theorem resumeCommonProtocolWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    {entries : List (CommonEntry previous cached request fresh refinement)}
    (stopped : CommonStop prepared previous cached request fresh refinement commonBank Error entries)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((resumeCommonProtocolWith handler invalid prepared previous cached request fresh refinement
      commonBank stopped).run oracle).value = .ok completed ∧
      let query := commonEntryQuery previous cached request fresh refinement stopped.failed
      completed.trace = stopped.beforeTrace ++
        ⟨.inr (commonBank, query), .inr ⟨commonBank, Common.Observation.originalReply commonBank request query⟩⟩ ::
          originalCommonTrace prepared previous cached request fresh refinement commonBank stopped.after := by
  let query := commonEntryQuery previous cached request fresh refinement stopped.failed
  let point := commonPoint query
  let choice := NumericalPoint.selectBank Horner.Real.source commonBank point.val request
  let retry : Protocol OuterQuestion OuterReply (Except (SelectionFailure point request choice Error) choice.Reply) :=
    match stopped.reason with
    | .initial _ => selectionProtocolWith point handler invalid request choice
    | .pending pending => (resumeProtocolWith point handler invalid request choice pending).map
        (fun result => result.mapError SelectionFailure.pending)
  have retryReturned : (retry.run oracle).value = .ok (originalSelectionReply point request choice) := by
    dsimp only [retry]
    cases stopped.reason with
    | initial error => exact selectionProtocolWith_original point handler invalid request choice oracle answers
    | pending pending =>
        rw [Protocol.map_run_value, resumeProtocolWith_original point handler invalid request choice pending oracle
          answers]
        rfl
  obtain ⟨tail, tailReturned⟩ := commonProtocolWith_original handler invalid prepared previous cached request fresh
    refinement commonBank stopped.after oracle answers
  have tailTrace := commonProtocolWith_original_trace handler invalid prepared previous cached request fresh
    refinement commonBank stopped.after oracle answers tail tailReturned
  let observed := commonPointReply commonBank request query (originalSelectionReply point request choice)
  let children := appendCommonBatch previous cached request fresh refinement commonBank stopped.before
    (stopped.failed :: stopped.after) stopped.completed
    (Common.Observation.prepend commonBank previous fresh.val.frontier request refinement stopped.failed
      stopped.after observed.point tail.value)
  let exchange : Basic.Exchange (Continuation.Query prepared) (Continuation.Reply prepared cached request) :=
    ⟨.inr (commonBank, query), .inr ⟨commonBank, observed⟩⟩
  refine ⟨⟨stopped.entries_eq.symm ▸ children, stopped.beforeTrace ++ exchange :: tail.trace⟩, ?_, ?_⟩
  · unfold resumeCommonProtocolWith
    rw [Protocol.bind_run_value, retryReturned, Protocol.map_run_value, tailReturned]
  · change stopped.beforeTrace ++ exchange :: tail.trace = _
    dsimp only [exchange, observed]
    erw [commonPointReply_eq, tailTrace]

/-- An actual common retry preserves its original bank-bearing prefix through failure or completion.

The explicit input prefix distinguishes a stop produced by earlier execution
from an independently supplied stop with arbitrary recorded exchanges. -/
theorem resumeCommonProtocolWith_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (prepared : Preparation Horner.Real.modulus) (previous : NumericalFrontier Horner.Real.source)
    (cached : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)
    (fresh : CertifiedResult Horner.Real.modulus cached request)
    (refinement : Partition.Unit.Common.CommonRefinement previous.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    {entries : List (CommonEntry previous cached request fresh refinement)}
    (stopped : CommonStop prepared previous cached request fresh refinement commonBank Error entries)
    (prior : stopped.beforeTrace =
      originalCommonTrace prepared previous cached request fresh refinement commonBank stopped.before)
    (oracle : OuterQuestion → OuterReply)
    (result : Except (CommonStop prepared previous cached request fresh refinement commonBank Error entries)
      (Basic.Execution (Continuation.Query prepared) (Continuation.Reply prepared cached request)
        (CommonBatch previous cached request fresh refinement commonBank entries)))
    (returned : ((resumeCommonProtocolWith handler invalid prepared previous cached request fresh refinement
      commonBank stopped).run oracle).value = result) :
    match result with
    | .error later => later.beforeTrace =
        originalCommonTrace prepared previous cached request fresh refinement commonBank later.before
    | .ok completed => completed.trace =
        originalCommonTrace prepared previous cached request fresh refinement commonBank entries := by
  let query := commonEntryQuery previous cached request fresh refinement stopped.failed
  let point := commonPoint query
  let choice := NumericalPoint.selectBank Horner.Real.source commonBank point.val request
  let retry : Protocol OuterQuestion OuterReply (Except (SelectionFailure point request choice Error) choice.Reply) :=
    match stopped.reason with
    | .initial _ => selectionProtocolWith point handler invalid request choice
    | .pending pending => (resumeProtocolWith point handler invalid request choice pending).map
        (fun value => value.mapError SelectionFailure.pending)
  unfold resumeCommonProtocolWith at returned
  change ((retry.bind _).run oracle).value = result at returned
  rw [Protocol.bind_run_value] at returned
  cases retried : (retry.run oracle).value with
  | error failure =>
      rw [retried] at returned
      cases returned
      exact prior
  | ok reply =>
      rw [retried, Protocol.map_run_value] at returned
      cases tail : ((commonProtocolWith handler invalid prepared previous cached request fresh refinement commonBank
          stopped.after).run oracle).value with
      | error later =>
          have traceLaw := commonProtocolWith_trace handler invalid prepared previous cached request fresh refinement
            commonBank stopped.after oracle (.error later) tail
          rw [tail] at returned
          cases returned
          change stopped.beforeTrace ++
              ⟨.inr (commonBank, query), .inr ⟨commonBank, commonPointReply commonBank request query reply⟩⟩ ::
                later.beforeTrace =
            originalCommonTrace prepared previous cached request fresh refinement commonBank
              (stopped.before ++ stopped.failed :: later.before)
          rewrite [prior, traceLaw, originalCommonTrace_append, originalCommonTrace, stopped.missing]
          erw [commonPointReply_eq commonBank request query reply]
      | ok completed =>
          have traceLaw := commonProtocolWith_trace handler invalid prepared previous cached request fresh refinement
            commonBank stopped.after oracle (.ok completed) tail
          rw [tail] at returned
          cases returned
          change stopped.beforeTrace ++
              ⟨.inr (commonBank, query), .inr ⟨commonBank, commonPointReply commonBank request query reply⟩⟩ ::
                completed.trace =
            originalCommonTrace prepared previous cached request fresh refinement commonBank entries
          rewrite [prior, traceLaw]
          rewrite (config := {transparency := .default}) [commonPointReply_eq commonBank request query reply]
          conv_rhs => rw [stopped.entries_eq, originalCommonTrace_append, originalCommonTrace, stopped.missing]

/-- The exact prepared numerical operation and effective bank of a saved real history. -/
@[expose] def prepared (_state : Real.integrationProcess.State) (request : AccuracyRequest) :=
  Preparation.prepare Horner.Real.modulus request

/-- The actual point bank supplied by the original saved history. -/
@[expose] def bank (state : Real.integrationProcess.State) :=
  let producer := NumericalFrontier.Continuous.producer Horner.Real.modulus
  Producer.effectiveBank state.1 (producer.retainedReadings state.2)

set_option genInjectivity false in
/-- A stopped finite history retains the actual fresh or common-stage progress. -/
inductive FiniteHistoryStop (state : Real.integrationProcess.State) (request : AccuracyRequest) (Error : Type) where
  /-- The fresh mesh stopped before its common refinement was constructed. -/
  | fresh (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
      (cached : List (NumericalPoint Horner.Real.source))
      (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
      (effective : List (NumericalPoint Horner.Real.source))
      (effective_eq : effective = Producer.effectiveBank state.1 cached)
      (stopped : FreshStop (prepared state request) effective request Error
        (prepared state request).partition.intervals.attach)
  /-- The common refinement stopped after retaining its actual returned fresh result. -/
  | common (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
      (cached : List (NumericalPoint Horner.Real.source))
      (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
      (effective : List (NumericalPoint Horner.Real.source))
      (effective_eq : effective = Producer.effectiveBank state.1 cached)
      (fresh : CertifiedResult Horner.Real.modulus effective request)
      (refinement : Partition.Unit.Common.CommonRefinement state.1.partition fresh.val.frontier.partition)
      (refinement_eq : refinement =
        Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition)
      (commonBank : List (NumericalPoint Horner.Real.source))
      (bank_eq : commonBank = Continuation.available state.1 effective fresh.val)
      (freshTrace : Basic.Trace (Continuation.Query (prepared state request))
        (Continuation.Reply (prepared state request) effective request))
      (stopped : CommonStop (prepared state request) state.1 effective request fresh refinement commonBank Error
        refinement.entries.attach)

/-- The retained numerical prefixes of a finite history stop have their original ordered exchanges.

For a common-stage stop this includes the entire preceding fresh traversal as
well as the completed common children. The claim is established for actual
executions; it is not automatic for an independently supplied stop. -/
def FiniteHistoryStop.originalPrefixes {Error : Type} {state : Real.integrationProcess.State}
    {request : AccuracyRequest} (stopped : FiniteHistoryStop state request Error) : Prop :=
  match stopped with
  | .fresh _ _ _ effective _ progress =>
      progress.beforeTrace = originalFreshTrace (prepared state request) effective request progress.before
  | .common _ _ _ effective _ freshResult refinement _ commonBank _ freshTrace progress =>
      freshTrace = originalFreshTrace (prepared state request) effective request
        (prepared state request).partition.intervals.attach ∧
      progress.beforeTrace = originalCommonTrace (prepared state request) state.1 effective request
        freshResult refinement commonBank progress.before

/-- Assemble a complete returned common batch into the next original history state. -/
@[expose] def finishFiniteCommon (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (cached : List (NumericalPoint Horner.Real.source))
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (fresh : CertifiedResult Horner.Real.modulus effective request)
    (refinement : Partition.Unit.Common.CommonRefinement state.1.partition fresh.val.frontier.partition)
    (refinement_eq : refinement =
      Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (bank_eq : commonBank = Continuation.available state.1 effective fresh.val)
    (children : CommonBatch state.1 effective request fresh refinement commonBank refinement.entries.attach) :
    Real.integrationProcess.State :=
  let common : Common.Observation.Certified commonBank state.1 fresh.val.frontier request :=
    ⟨Common.Observation.assemble commonBank state.1 fresh.val.frontier request refinement children,
      Common.Observation.assemble_eq commonBank state.1 fresh.val.frontier request refinement refinement_eq children⟩
  let originalFresh : CertifiedResult Horner.Real.modulus (Producer.effectiveBank state.1 cached) request :=
    effective_eq ▸ fresh
  have sameCommon : Common.Observation.Certified commonBank state.1 fresh.val.frontier request =
      Common.Observation.Certified (Continuation.available state.1 (Producer.effectiveBank state.1 cached)
        originalFresh.val)
        state.1 originalFresh.val.frontier request := by
    cases effective_eq
    cases bank_eq
    rfl
  let originalCommon := cast sameCommon common
  let step := Continuation.fromCertified Horner.Real.modulus state.1 cached request originalFresh originalCommon
  ⟨step.frontier, RefiningController.History.next state.2 step⟩

/-- The returned common children produce the complete original next history state.

The retained saved readings and the inaccurate prior frontier identify the
same producer request, including its cached data and history, for any returned
certified fresh and common observations. -/
theorem finishFiniteCommon_eq_request (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (cached : List (NumericalPoint Horner.Real.source))
    (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (fresh : CertifiedResult Horner.Real.modulus effective request)
    (refinement : Partition.Unit.Common.CommonRefinement state.1.partition fresh.val.frontier.partition)
    (refinement_eq : refinement =
      Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (bank_eq : commonBank = Continuation.available state.1 effective fresh.val)
    (children : CommonBatch state.1 effective request fresh refinement commonBank refinement.entries.attach)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance) :
    finishFiniteCommon state request cached effective effective_eq fresh refinement refinement_eq commonBank bank_eq
      children =
      Real.integrationProcess.request state request.tolerance request.positive := by
  subst cached
  unfold finishFiniteCommon
  dsimp only
  rw [Continuation.fromCertified_eq _ _ _ _ _ _ notAccurate]
  rfl

/-- Continue a returned fresh result through its actual common refinement. -/
@[expose] def finiteCommonHistoryWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
    (cached : List (NumericalPoint Horner.Real.source))
    (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (fresh : CertifiedResult Horner.Real.modulus effective request)
    (refinement : Partition.Unit.Common.CommonRefinement state.1.partition fresh.val.frontier.partition)
    (refinement_eq : refinement =
      Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (bank_eq : commonBank = Continuation.available state.1 effective fresh.val)
    (freshTrace : Basic.Trace (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) effective request)) :
    Protocol OuterQuestion OuterReply (Except (FiniteHistoryStop state request Error)
      (Basic.Execution (Continuation.Query (prepared state request))
        (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)) :=
  let entries := refinement.entries.attach
  have originalBank : effective = bank state :=
    effective_eq.trans (congrArg (Producer.effectiveBank state.1) cached_eq)
  (commonProtocolWith handler invalid (prepared state request) state.1 effective request fresh refinement commonBank
    entries).map
    fun result => match result with
    | .error stopped => .error (.common notAccurate cached cached_eq effective effective_eq fresh refinement
        refinement_eq commonBank bank_eq freshTrace stopped)
    | .ok completed => .ok ⟨finishFiniteCommon state request cached effective effective_eq fresh refinement
        refinement_eq commonBank bank_eq completed.value, originalBank ▸ (freshTrace ++ completed.trace)⟩

/-- An actual common-stage failure retains original fresh and completed-child prefixes. -/
theorem finiteCommonHistoryWith_stopped_prefix {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
    (cached : List (NumericalPoint Horner.Real.source))
    (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (fresh : CertifiedResult Horner.Real.modulus effective request)
    (refinement : Partition.Unit.Common.CommonRefinement state.1.partition fresh.val.frontier.partition)
    (refinement_eq : refinement =
      Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (bank_eq : commonBank = Continuation.available state.1 effective fresh.val)
    (freshTrace : Basic.Trace (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) effective request))
    (freshPrefix : freshTrace = originalFreshTrace (prepared state request) effective request
      (prepared state request).partition.intervals.attach)
    (oracle : OuterQuestion → OuterReply) (stopped : FiniteHistoryStop state request Error)
    (returned : ((finiteCommonHistoryWith handler invalid state request notAccurate cached cached_eq effective
      effective_eq fresh refinement refinement_eq commonBank bank_eq freshTrace).run oracle).value = .error stopped) :
    stopped.originalPrefixes := by
  unfold finiteCommonHistoryWith at returned
  rw [Protocol.map_run_value] at returned
  cases common : ((commonProtocolWith handler invalid (prepared state request) state.1 effective request fresh
      refinement commonBank refinement.entries.attach).run oracle).value with
  | error progress =>
      have traceLaw := commonProtocolWith_trace handler invalid (prepared state request) state.1 effective request fresh
        refinement commonBank refinement.entries.attach oracle (.error progress) common
      rw [common] at returned
      cases returned
      exact ⟨freshPrefix, traceLaw⟩
  | ok completed =>
      rw [common] at returned
      cases returned

/-- Original tagged replies complete the common stage with the original history state. -/
theorem finiteCommonHistoryWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
    (cached : List (NumericalPoint Horner.Real.source))
    (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (fresh : CertifiedResult Horner.Real.modulus effective request)
    (refinement : Partition.Unit.Common.CommonRefinement state.1.partition fresh.val.frontier.partition)
    (refinement_eq : refinement =
      Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition)
    (commonBank : List (NumericalPoint Horner.Real.source))
    (bank_eq : commonBank = Continuation.available state.1 effective fresh.val)
    (freshTrace : Basic.Trace (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) effective request)) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((finiteCommonHistoryWith handler invalid state request notAccurate cached cached_eq effective
      effective_eq fresh refinement refinement_eq commonBank bank_eq freshTrace).run oracle).value = .ok completed ∧
      completed.value = Real.integrationProcess.request state request.tolerance request.positive := by
  obtain ⟨children, success⟩ := commonProtocolWith_original handler invalid (prepared state request) state.1 effective
    request fresh refinement commonBank refinement.entries.attach oracle answers
  have originalBank : effective = bank state :=
    effective_eq.trans (congrArg (Producer.effectiveBank state.1) cached_eq)
  refine ⟨⟨finishFiniteCommon state request cached effective effective_eq fresh refinement refinement_eq commonBank
    bank_eq children.value,
    originalBank ▸ (freshTrace ++ children.trace)⟩, ?_, ?_⟩
  · unfold finiteCommonHistoryWith
    rw [Protocol.map_run_value, success]
  · exact finishFiniteCommon_eq_request state request cached cached_eq effective effective_eq fresh refinement
      refinement_eq commonBank bank_eq children.value notAccurate

/-- Assemble returned fresh cells and continue the original common refinement. -/
@[expose] def finiteFreshHistoryWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
    (cached : List (NumericalPoint Horner.Real.source))
    (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (completed : Basic.Execution (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) effective request)
      (CachedCells (prepared state request) effective (prepared state request).partition.intervals.attach)) :
    Protocol OuterQuestion OuterReply (Except (FiniteHistoryStop state request Error)
      (Basic.Execution (Continuation.Query (prepared state request))
        (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)) :=
  let fresh : CertifiedResult Horner.Real.modulus effective request :=
    ⟨resultFromCells (prepared state request) effective completed.value,
      resultFromCells_eq Horner.Real.modulus effective request completed.value⟩
  let commonBank := Continuation.available state.1 effective fresh.val
  let refinement := Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition
  finiteCommonHistoryWith handler invalid state request notAccurate cached cached_eq effective effective_eq fresh
    refinement rfl commonBank rfl completed.trace

/-- Original tagged replies complete the remaining history after its fresh mesh. -/
theorem finiteFreshHistoryWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
    (cached : List (NumericalPoint Horner.Real.source))
    (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (completed : Basic.Execution (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) effective request)
      (CachedCells (prepared state request) effective (prepared state request).partition.intervals.attach))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ returned, ((finiteFreshHistoryWith handler invalid state request notAccurate cached cached_eq effective
      effective_eq completed).run oracle).value = .ok returned ∧
      returned.value = Real.integrationProcess.request state request.tolerance request.positive := by
  unfold finiteFreshHistoryWith
  exact finiteCommonHistoryWith_original handler invalid state request notAccurate cached cached_eq effective
    effective_eq _ _ rfl _ rfl completed.trace oracle answers

/-- Execute a saved history using finite fresh and common point traversals. -/
@[expose] def finiteHistoryWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest) :
    Protocol OuterQuestion OuterReply (Except (FiniteHistoryStop state request Error)
      (Basic.Execution (Continuation.Query (prepared state request))
        (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)) :=
  if adequate : (integralBound state.1.cells).width < request.tolerance then
    Protocol.pure (.ok ⟨⟨state.1, RefiningController.History.next state.2 (.reused request adequate)⟩, []⟩)
  else
    let cached := (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2
    let effective := Producer.effectiveBank state.1 cached
    (freshProtocolWith handler invalid (prepared state request) effective request
      (prepared state request).partition.intervals.attach).bind fun result => match result with
      | .error stopped => Protocol.pure (.error (.fresh adequate cached rfl effective rfl stopped))
      | .ok completed => finiteFreshHistoryWith handler invalid state request adequate cached rfl effective rfl
          completed

/-- Every stop returned by an actual finite history retains original numerical prefixes.

The outer handler may return arbitrary replies or fail. The statement covers
both the stopped fresh mesh and a later stopped common refinement. -/
theorem finiteHistoryWith_stopped_prefix {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest) (oracle : OuterQuestion → OuterReply)
    (stopped : FiniteHistoryStop state request Error)
    (returned : ((finiteHistoryWith handler invalid state request).run oracle).value = .error stopped) :
    stopped.originalPrefixes := by
  by_cases adequate : (integralBound state.1.cells).width < request.tolerance
  · unfold finiteHistoryWith at returned
    rw [dite_eq_left adequate] at returned
    cases returned
  · let cached := (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2
    let effective := Producer.effectiveBank state.1 cached
    unfold finiteHistoryWith at returned
    rw [dite_eq_right adequate, Protocol.bind_run_value] at returned
    cases fresh : ((freshProtocolWith handler invalid (prepared state request) effective request
        (prepared state request).partition.intervals.attach).run oracle).value with
    | error progress =>
        have traceLaw := freshProtocolWith_trace handler invalid (prepared state request) effective request
          (prepared state request).partition.intervals.attach oracle (.error progress) fresh
        rw [fresh] at returned
        cases returned
        exact traceLaw
    | ok completed =>
        have traceLaw := freshProtocolWith_trace handler invalid (prepared state request) effective request
          (prepared state request).partition.intervals.attach oracle (.ok completed) fresh
        rw [fresh] at returned
        unfold finiteFreshHistoryWith at returned
        exact finiteCommonHistoryWith_stopped_prefix handler invalid state request adequate cached rfl effective rfl
          _ _ rfl _ rfl completed.trace traceLaw oracle stopped returned

/-- Original tagged replies complete a finite history with its original requested state. -/
theorem finiteHistoryWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((finiteHistoryWith handler invalid state request).run oracle).value = .ok completed ∧
      completed.value = Real.integrationProcess.request state request.tolerance request.positive := by
  by_cases adequate : (integralBound state.1.cells).width < request.tolerance
  · refine ⟨⟨⟨state.1, RefiningController.History.next state.2 (.reused request adequate)⟩, []⟩, ?_, ?_⟩
    · unfold finiteHistoryWith
      rw [dite_eq_left adequate]
      rfl
    · change (⟨state.1, RefiningController.History.next state.2 (.reused request adequate)⟩ :
        Real.integrationProcess.State) =
        ⟨(Producer.advanceWithBank (NumericalFrontier.Continuous.producer Horner.Real.modulus)
          (fun _ => (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
          state.1 request).frontier,
          RefiningController.History.next state.2 (Producer.advanceWithBank
            (NumericalFrontier.Continuous.producer Horner.Real.modulus)
            (fun _ => (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
            state.1 request)⟩
      rw [Producer.advanceWithBank_reused _ _ _ _ adequate]
      rfl
  · obtain ⟨fresh, success⟩ := freshProtocolWith_original handler invalid (prepared state request)
      (Producer.effectiveBank state.1
        ((NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2))
      request (prepared state request).partition.intervals.attach oracle answers
    obtain ⟨completed, returned, value⟩ :=
      finiteFreshHistoryWith_original handler invalid state request adequate _ rfl _ rfl fresh oracle answers
    refine ⟨completed, ?_, value⟩
    unfold finiteHistoryWith
    rw [dite_eq_right adequate, Protocol.bind_run_value, success]
    exact returned

/-- The actual original-reply finite history trace, including complete point replies.

A reused frontier emits no exchange. Otherwise the trace uses the actual
returned fresh cells, common refinement and common bank in occurrence order. -/
def OriginalHistoryTrace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest) (oracle : OuterQuestion → OuterReply)
    (trace : Basic.Trace (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) (bank state) request)) : Prop :=
  (integralBound state.1.cells).width < request.tolerance ∧ trace = [] ∨
        ∃ fresh : Basic.Execution (Continuation.Query (prepared state request))
          (Continuation.Reply (prepared state request) (bank state) request)
          (CachedCells (prepared state request) (bank state) (prepared state request).partition.intervals.attach),
          ((freshProtocolWith handler invalid (prepared state request) (bank state) request
            (prepared state request).partition.intervals.attach).run oracle).value = .ok fresh ∧
          let result : CertifiedResult Horner.Real.modulus (bank state) request :=
            ⟨resultFromCells (prepared state request) (bank state) fresh.value,
              resultFromCells_eq Horner.Real.modulus (bank state) request fresh.value⟩
          let refinement := Partition.Unit.Common.commonRefinement state.1.partition result.val.frontier.partition
          let commonBank := Continuation.available state.1 (bank state) result.val
          trace = originalFreshTrace (prepared state request) (bank state) request
              (prepared state request).partition.intervals.attach ++
            originalCommonTrace (prepared state request) state.1 (bank state) request result refinement commonBank
              refinement.entries.attach

/-- Original replies return the complete history with its ordered finite point exchanges. -/
theorem finiteHistoryWith_original_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((finiteHistoryWith handler invalid state request).run oracle).value = .ok completed ∧
      completed.value = Real.integrationProcess.request state request.tolerance request.positive ∧
      OriginalHistoryTrace handler invalid state request oracle completed.trace := by
  unfold OriginalHistoryTrace
  by_cases adequate : (integralBound state.1.cells).width < request.tolerance
  · obtain ⟨completed, returned, value⟩ := finiteHistoryWith_original handler invalid state request oracle answers
    refine ⟨completed, returned, value, Or.inl ⟨adequate, ?_⟩⟩
    unfold finiteHistoryWith at returned
    rw [dite_eq_left adequate] at returned
    cases returned
    rfl
  · let cached := (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2
    let effective := Producer.effectiveBank state.1 cached
    obtain ⟨fresh, freshReturned⟩ := freshProtocolWith_original handler invalid (prepared state request)
      effective request (prepared state request).partition.intervals.attach oracle answers
    let result : CertifiedResult Horner.Real.modulus effective request :=
      ⟨resultFromCells (prepared state request) effective fresh.value,
        resultFromCells_eq Horner.Real.modulus effective request fresh.value⟩
    let refinement := Partition.Unit.Common.commonRefinement state.1.partition result.val.frontier.partition
    let commonBank := Continuation.available state.1 effective result.val
    obtain ⟨children, childrenReturned⟩ := commonProtocolWith_original handler invalid (prepared state request)
      state.1 effective request result refinement commonBank refinement.entries.attach oracle answers
    have freshTrace := freshProtocolWith_original_trace handler invalid (prepared state request) effective request
      (prepared state request).partition.intervals.attach oracle answers fresh freshReturned
    have commonTrace := commonProtocolWith_original_trace handler invalid (prepared state request) state.1 effective
      request result refinement commonBank refinement.entries.attach oracle answers children childrenReturned
    let completed := (⟨finishFiniteCommon state request cached effective rfl result refinement rfl commonBank rfl
      children.value, fresh.trace ++ children.trace⟩ :
        Basic.Execution (Continuation.Query (prepared state request))
          (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)
    refine ⟨completed, ?_, ?_, Or.inr ⟨fresh, freshReturned, ?_⟩⟩
    · unfold finiteHistoryWith
      rw [dite_eq_right adequate, Protocol.bind_run_value, freshReturned]
      unfold finiteFreshHistoryWith finiteCommonHistoryWith
      rw [Protocol.map_run_value, childrenReturned]
    · exact finishFiniteCommon_eq_request state request cached rfl effective rfl result refinement rfl commonBank rfl
        children.value adequate
    · change fresh.trace ++ children.trace = _
      rw [freshTrace, commonTrace]
      rfl

/-- A refining finite history has the canonical ordered original-reply trace. -/
private theorem finiteHistoryWith_refining_trace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
    (fresh : CertifiedResult Horner.Real.modulus (bank state) request)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question))
    (completed : Basic.Execution (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)
    (returned : ((finiteHistoryWith handler invalid state request).run oracle).value = .ok completed) :
    let refinement := Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition
    let commonBank := Continuation.available state.1 (bank state) fresh.val
    completed.trace = originalFreshTrace (prepared state request) (bank state) request
        (prepared state request).partition.intervals.attach ++
      originalCommonTrace (prepared state request) state.1 (bank state) request fresh refinement commonBank
        refinement.entries.attach := by
  obtain ⟨actual, actualReturned, _, trace⟩ :=
    finiteHistoryWith_original_trace handler invalid state request oracle answers
  have same : actual = completed := Except.ok.inj (actualReturned.symm.trans returned)
  cases same
  rcases trace with reused | ⟨freshExecution, _, historyTrace⟩
  · exact (notAccurate reused.1).elim
  · let original : CertifiedResult Horner.Real.modulus (bank state) request :=
      ⟨resultFromCells (prepared state request) (bank state) freshExecution.value,
        resultFromCells_eq Horner.Real.modulus (bank state) request freshExecution.value⟩
    have equal : fresh = original := Subtype.ext (fresh.property.trans original.property.symm)
    rw [equal]
    exact historyTrace

/-- Resume a finite history from its retained fresh or common-stage progress. -/
@[expose] def resumeFiniteHistoryWith {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (stopped : FiniteHistoryStop state request Error) :
    Protocol OuterQuestion OuterReply (Except (FiniteHistoryStop state request Error)
      (Basic.Execution (Continuation.Query (prepared state request))
        (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)) :=
  match stopped with
  | .fresh notAccurate cached cached_eq effective effective_eq progress =>
      (resumeFreshProtocolWith handler invalid (prepared state request) effective request progress).bind
        fun result =>
        match result with
        | .error later => Protocol.pure (.error (.fresh notAccurate cached cached_eq effective effective_eq later))
        | .ok completed => finiteFreshHistoryWith handler invalid state request notAccurate cached cached_eq effective
            effective_eq completed
  | .common notAccurate cached cached_eq effective effective_eq fresh refinement refinement_eq commonBank bank_eq
      freshTrace progress =>
      have originalBank : effective = bank state :=
        effective_eq.trans (congrArg (Producer.effectiveBank state.1) cached_eq)
      (resumeCommonProtocolWith handler invalid (prepared state request) state.1 effective request fresh
        refinement commonBank progress).map
        fun result => match result with
        | .error later => .error (.common notAccurate cached cached_eq effective effective_eq fresh refinement
            refinement_eq commonBank bank_eq freshTrace later)
        | .ok completed => .ok ⟨finishFiniteCommon state request cached effective effective_eq fresh refinement
            refinement_eq commonBank bank_eq completed.value, originalBank ▸ (freshTrace ++ completed.trace)⟩

/-- An actual finite retry preserves its retained original numerical prefixes.

The input stop must already carry the original prefixes. A repeated failure,
a later failure, or a transition from the fresh traversal to the common stage
retains that property without requiring successful outer replies. -/
theorem resumeFiniteHistoryWith_stopped_prefix {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (stopped : FiniteHistoryStop state request Error) (prior : stopped.originalPrefixes)
    (oracle : OuterQuestion → OuterReply) (later : FiniteHistoryStop state request Error)
    (returned : ((resumeFiniteHistoryWith handler invalid state request stopped).run oracle).value = .error later) :
    later.originalPrefixes := by
  cases stopped with
  | fresh notAccurate cached cached_eq effective effective_eq progress =>
      change progress.beforeTrace = originalFreshTrace (prepared state request) effective request progress.before
        at prior
      unfold resumeFiniteHistoryWith at returned
      rw [Protocol.bind_run_value] at returned
      cases resumed : ((resumeFreshProtocolWith handler invalid (prepared state request) effective request progress).run
          oracle).value with
      | error next =>
          have traceLaw := resumeFreshProtocolWith_trace handler invalid (prepared state request) effective request
            progress prior oracle (.error next) resumed
          rw [resumed] at returned
          cases returned
          exact traceLaw
      | ok completed =>
          have traceLaw := resumeFreshProtocolWith_trace handler invalid (prepared state request) effective request
            progress prior oracle (.ok completed) resumed
          rw [resumed] at returned
          unfold finiteFreshHistoryWith at returned
          exact finiteCommonHistoryWith_stopped_prefix handler invalid state request notAccurate cached cached_eq
            effective effective_eq _ _ rfl _ rfl completed.trace traceLaw oracle later returned
  | common notAccurate cached cached_eq effective effective_eq fresh refinement refinement_eq commonBank bank_eq
      freshTrace progress =>
      change freshTrace = originalFreshTrace (prepared state request) effective request
          (prepared state request).partition.intervals.attach ∧
        progress.beforeTrace = originalCommonTrace (prepared state request) state.1 effective request fresh refinement
          commonBank progress.before at prior
      unfold resumeFiniteHistoryWith at returned
      rw [Protocol.map_run_value] at returned
      cases resumed : ((resumeCommonProtocolWith handler invalid (prepared state request) state.1 effective request
          fresh refinement commonBank progress).run oracle).value with
      | error next =>
          have traceLaw := resumeCommonProtocolWith_trace handler invalid (prepared state request) state.1 effective
            request fresh refinement commonBank progress prior.2 oracle (.error next) resumed
          rw [resumed] at returned
          cases returned
          exact ⟨prior.1, traceLaw⟩
      | ok completed =>
          rw [resumed] at returned
          cases returned

/-- The complete trace of an original-reply retry extends its actual retained prefix. -/
def ResumedHistoryTrace {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (stopped : FiniteHistoryStop state request Error) (oracle : OuterQuestion → OuterReply)
    (trace : Basic.Trace (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) (bank state) request)) : Prop :=
  match stopped with
  | .fresh _ _ cached_eq effective effective_eq progress =>
      let originalBank : effective = bank state :=
        effective_eq.trans (congrArg (Producer.effectiveBank state.1) cached_eq)
      ∃ fresh, ((resumeFreshProtocolWith handler invalid (prepared state request) effective request progress).run
        oracle).value = .ok fresh ∧
        fresh.trace = progress.beforeTrace ++
          ⟨.inl progress.failed, .inl (originalCachedReply (prepared state request) effective progress.failed)⟩ ::
            originalFreshTrace (prepared state request) effective request progress.after ∧
        let result : CertifiedResult Horner.Real.modulus effective request :=
          ⟨resultFromCells (prepared state request) effective fresh.value,
            resultFromCells_eq Horner.Real.modulus effective request fresh.value⟩
        let refinement := Partition.Unit.Common.commonRefinement state.1.partition result.val.frontier.partition
        let commonBank := Continuation.available state.1 effective result.val
        trace = originalBank ▸ (fresh.trace ++ originalCommonTrace (prepared state request) state.1 effective
          request result refinement commonBank refinement.entries.attach)
  | .common _ _ cached_eq effective effective_eq fresh refinement _ commonBank _ freshTrace progress =>
      let originalBank : effective = bank state :=
        effective_eq.trans (congrArg (Producer.effectiveBank state.1) cached_eq)
      let query := commonEntryQuery state.1 effective request fresh refinement progress.failed
      trace = originalBank ▸ (freshTrace ++ (progress.beforeTrace ++
        ⟨.inr (commonBank, query), .inr ⟨commonBank, Common.Observation.originalReply commonBank request query⟩⟩ ::
          originalCommonTrace (prepared state request) state.1 effective request fresh refinement commonBank
            progress.after))

/-- Original replies complete a finite retry, retaining its actual prefix and complete point exchanges. -/
theorem resumeFiniteHistoryWith_original {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (stopped : FiniteHistoryStop state request Error) (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((resumeFiniteHistoryWith handler invalid state request stopped).run oracle).value =
      .ok completed ∧ completed.value = Real.integrationProcess.request state request.tolerance request.positive ∧
      ResumedHistoryTrace handler invalid state request stopped oracle completed.trace := by
  cases stopped with
  | fresh notAccurate cached cached_eq effective effective_eq progress =>
      obtain ⟨fresh, freshReturned, freshTrace⟩ := resumeFreshProtocolWith_original handler invalid
        (prepared state request) effective request progress oracle answers
      let result : CertifiedResult Horner.Real.modulus effective request :=
        ⟨resultFromCells (prepared state request) effective fresh.value,
          resultFromCells_eq Horner.Real.modulus effective request fresh.value⟩
      let refinement := Partition.Unit.Common.commonRefinement state.1.partition result.val.frontier.partition
      let commonBank := Continuation.available state.1 effective result.val
      obtain ⟨children, childrenReturned⟩ := commonProtocolWith_original handler invalid (prepared state request)
        state.1 effective request result refinement commonBank refinement.entries.attach oracle answers
      have commonTrace := commonProtocolWith_original_trace handler invalid (prepared state request) state.1 effective
        request result refinement commonBank refinement.entries.attach oracle answers children childrenReturned
      have originalBank : effective = bank state :=
        effective_eq.trans (congrArg (Producer.effectiveBank state.1) cached_eq)
      refine ⟨⟨finishFiniteCommon state request cached effective effective_eq result refinement rfl commonBank rfl
        children.value, originalBank ▸ (fresh.trace ++ children.trace)⟩, ?_, ?_, ?_⟩
      · unfold resumeFiniteHistoryWith
        rw [Protocol.bind_run_value, freshReturned]
        unfold finiteFreshHistoryWith finiteCommonHistoryWith
        rw [Protocol.map_run_value, childrenReturned]
      · exact finishFiniteCommon_eq_request state request cached cached_eq effective effective_eq result refinement rfl
          commonBank rfl children.value notAccurate
      · unfold ResumedHistoryTrace
        refine ⟨fresh, freshReturned, freshTrace, ?_⟩
        rw [commonTrace]
  | common notAccurate cached cached_eq effective effective_eq fresh refinement refinement_eq commonBank bank_eq
      freshTrace progress =>
      obtain ⟨children, childrenReturned, childrenTrace⟩ := resumeCommonProtocolWith_original handler invalid
        (prepared state request) state.1 effective request fresh refinement commonBank progress oracle answers
      have originalBank : effective = bank state :=
        effective_eq.trans (congrArg (Producer.effectiveBank state.1) cached_eq)
      refine ⟨⟨finishFiniteCommon state request cached effective effective_eq fresh refinement refinement_eq commonBank
        bank_eq children.value, originalBank ▸ (freshTrace ++ children.trace)⟩, ?_, ?_, ?_⟩
      · unfold resumeFiniteHistoryWith
        rw [Protocol.map_run_value, childrenReturned]
      · exact finishFiniteCommon_eq_request state request cached cached_eq effective effective_eq fresh refinement
          refinement_eq commonBank bank_eq children.value notAccurate
      · unfold ResumedHistoryTrace
        rw [childrenTrace]

/-- Original replies complete a retry with the complete original numerical execution.

The retained prefix must come from actual earlier execution. The equality
includes the requested value and every ordered numerical question and reply. -/
theorem resumeFiniteHistoryWith_original_execution {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (stopped : FiniteHistoryStop state request Error) (prior : stopped.originalPrefixes)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original question)) :
    ∃ completed, ((resumeFiniteHistoryWith handler invalid state request stopped).run oracle).value = .ok completed ∧
      ((finiteHistoryWith handler invalid state request).run oracle).value = .ok completed := by
  obtain ⟨completed, returned, value, trace⟩ :=
    resumeFiniteHistoryWith_original handler invalid state request stopped oracle answers
  obtain ⟨original, originalReturned, originalValue, _⟩ :=
    finiteHistoryWith_original_trace handler invalid state request oracle answers
  refine ⟨completed, returned, ?_⟩
  have same : completed = original := by
    apply Basic.Execution.ext
    · exact value.trans originalValue.symm
    · cases stopped with
      | fresh notAccurate cached cached_eq effective effective_eq progress =>
          change progress.beforeTrace = originalFreshTrace (prepared state request) effective request progress.before
            at prior
          change ResumedHistoryTrace handler invalid state request
            (.fresh notAccurate cached cached_eq effective effective_eq progress) oracle completed.trace at trace
          unfold ResumedHistoryTrace at trace
          obtain ⟨fresh, freshReturned, _, historyTrace⟩ := trace
          have freshTrace := resumeFreshProtocolWith_trace handler invalid (prepared state request) effective request
            progress prior oracle (.ok fresh) freshReturned
          rw [freshTrace] at historyTrace
          subst cached
          subst effective
          exact historyTrace.trans
            (finiteHistoryWith_refining_trace handler invalid state request notAccurate _ oracle answers
              original originalReturned).symm
      | common notAccurate cached cached_eq effective effective_eq fresh refinement refinement_eq commonBank bank_eq
          freshTrace progress =>
          change freshTrace = originalFreshTrace (prepared state request) effective request
              (prepared state request).partition.intervals.attach ∧
            progress.beforeTrace = originalCommonTrace (prepared state request) state.1 effective request fresh
              refinement commonBank progress.before at prior
          have tailTrace : originalCommonTrace (prepared state request) state.1 effective request fresh refinement
              commonBank (progress.failed :: progress.after) =
            ⟨.inr (commonBank, commonEntryQuery state.1 effective request fresh refinement progress.failed),
              .inr ⟨commonBank, Common.Observation.originalReply commonBank request
                (commonEntryQuery state.1 effective request fresh refinement progress.failed)⟩⟩ ::
              originalCommonTrace (prepared state request) state.1 effective request fresh refinement commonBank
                progress.after := by
            rw [originalCommonTrace, progress.missing]
          have commonTrace : progress.beforeTrace ++
              ⟨.inr (commonBank, commonEntryQuery state.1 effective request fresh refinement progress.failed),
                .inr ⟨commonBank, Common.Observation.originalReply commonBank request
                  (commonEntryQuery state.1 effective request fresh refinement progress.failed)⟩⟩ ::
                originalCommonTrace (prepared state request) state.1 effective request fresh refinement commonBank
                  progress.after =
            originalCommonTrace (prepared state request) state.1 effective request fresh refinement commonBank
              refinement.entries.attach := by
            rw [prior.2, ← tailTrace, ← originalCommonTrace_append, ← progress.entries_eq]
          dsimp only [ResumedHistoryTrace] at trace
          rw [prior.1, commonTrace] at trace
          subst cached
          subst effective
          subst refinement
          subst commonBank
          exact trace.trans
            (finiteHistoryWith_refining_trace handler invalid state request notAccurate fresh oracle answers
              original originalReturned).symm
  rw [same]
  exact originalReturned

/-- Successful fresh/common assembly returns the original requested history state. -/
private theorem finiteFreshHistoryWith_success_value {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance)
    (cached : List (NumericalPoint Horner.Real.source))
    (cached_eq : cached = (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2)
    (effective : List (NumericalPoint Horner.Real.source))
    (effective_eq : effective = Producer.effectiveBank state.1 cached)
    (completed : Basic.Execution (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) effective request)
      (CachedCells (prepared state request) effective (prepared state request).partition.intervals.attach))
    (oracle : OuterQuestion → OuterReply)
    (returned : Basic.Execution (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)
    (success : ((finiteFreshHistoryWith handler invalid state request notAccurate cached cached_eq effective
      effective_eq completed).run oracle).value = .ok returned) :
    returned.value = Real.integrationProcess.request state request.tolerance request.positive := by
  let fresh : CertifiedResult Horner.Real.modulus effective request :=
    ⟨resultFromCells (prepared state request) effective completed.value,
      resultFromCells_eq Horner.Real.modulus effective request completed.value⟩
  let refinement := Partition.Unit.Common.commonRefinement state.1.partition fresh.val.frontier.partition
  let commonBank := Continuation.available state.1 effective fresh.val
  change ((finiteCommonHistoryWith handler invalid state request notAccurate cached cached_eq effective effective_eq
    fresh refinement rfl commonBank rfl completed.trace).run oracle).value = .ok returned at success
  unfold finiteCommonHistoryWith at success
  rw [Protocol.map_run_value] at success
  cases common : ((commonProtocolWith handler invalid (prepared state request) state.1 effective request fresh
      refinement commonBank refinement.entries.attach).run oracle).value with
  | error stopped => rw [common] at success; cases success
  | ok children =>
      rw [common] at success
      cases success
      exact finishFiniteCommon_eq_request state request cached cached_eq effective effective_eq fresh refinement rfl
        commonBank rfl children.value notAccurate

/-- Any successful finite history returns its original requested state.

The handler may fail or return arbitrary tagged replies. This conditional claim
uses the certified returned cells and common children; it assumes no answers
for requests that were not actually completed. -/
theorem finiteHistoryWith_success_value {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest) (oracle : OuterQuestion → OuterReply)
    (completed : Basic.Execution (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)
    (success : ((finiteHistoryWith handler invalid state request).run oracle).value = .ok completed) :
    completed.value = Real.integrationProcess.request state request.tolerance request.positive := by
  by_cases adequate : (integralBound state.1.cells).width < request.tolerance
  · obtain ⟨canonical, returned, value⟩ := finiteHistoryWith_original
      (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id state request original
      (fun _ => rfl)
    unfold finiteHistoryWith at success returned
    rw [dite_eq_left adequate] at success returned
    cases success
    cases returned
    exact value
  · unfold finiteHistoryWith at success
    rw [dite_eq_right adequate, Protocol.bind_run_value] at success
    let cached := (NumericalFrontier.Continuous.producer Horner.Real.modulus).retainedReadings state.2
    let effective := Producer.effectiveBank state.1 cached
    cases fresh : ((freshProtocolWith handler invalid (prepared state request) effective request
        (prepared state request).partition.intervals.attach).run oracle).value with
    | error stopped => rw [fresh] at success; cases success
    | ok cells =>
        rw [fresh] at success
        exact finiteFreshHistoryWith_success_value handler invalid state request adequate cached rfl effective rfl
          cells oracle completed success

/-- Any successful finite history retry returns the original requested state.

The retained cache identities and certified cells determine the result even
when the supplied handler fails elsewhere. Original-prefix evidence is needed
separately for claims about the complete numerical trace. -/
theorem resumeFiniteHistoryWith_success_value {OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error Reply)) (invalid : Failure → Error)
    (state : Real.integrationProcess.State) (request : AccuracyRequest)
    (stopped : FiniteHistoryStop state request Error) (oracle : OuterQuestion → OuterReply)
    (completed : Basic.Execution (Continuation.Query (prepared state request))
      (Continuation.Reply (prepared state request) (bank state) request) Real.integrationProcess.State)
    (success : ((resumeFiniteHistoryWith handler invalid state request stopped).run oracle).value = .ok completed) :
    completed.value = Real.integrationProcess.request state request.tolerance request.positive := by
  cases stopped with
  | fresh notAccurate cached cached_eq effective effective_eq progress =>
      unfold resumeFiniteHistoryWith at success
      rw [Protocol.bind_run_value] at success
      cases restored : ((resumeFreshProtocolWith handler invalid (prepared state request) effective request
          progress).run oracle).value with
      | error later => rw [restored] at success; cases success
      | ok cells =>
          rw [restored] at success
          exact finiteFreshHistoryWith_success_value handler invalid state request notAccurate cached cached_eq
            effective effective_eq cells oracle completed success
  | common notAccurate cached cached_eq effective effective_eq fresh refinement refinement_eq commonBank bank_eq
      freshTrace progress =>
      unfold resumeFiniteHistoryWith at success
      rw [Protocol.map_run_value] at success
      cases restored : ((resumeCommonProtocolWith handler invalid (prepared state request) state.1 effective request
          fresh refinement commonBank progress).run oracle).value with
      | error later => rw [restored] at success; cases success
      | ok children =>
          rw [restored] at success
          cases success
          exact finishFiniteCommon_eq_request state request cached cached_eq effective effective_eq fresh refinement
            refinement_eq commonBank bank_eq children.value notAccurate

end Purelib.Integration.Exponential.Real.Observation.Progress

end
