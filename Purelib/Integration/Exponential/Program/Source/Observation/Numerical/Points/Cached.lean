module

public import Purelib.Integration.Exponential.Program.Source.Observation.Numerical.Points
public import Purelib.Integration.Cell.Numerical.Common.Observation.Independent.Cache
public import Purelib.Integration.Exponential.Real.Observation.Progress
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat (AccuracyRequest)
/-!
# Retained-bank finite-Taylor and Gaussian common points

The original left and right caller banks are extended with their own frontier
points once. The same effective lists select both the displayed point
requests and the original common-reading assembly. Failed operations retain
their original occurrence, completed readings and actual new point banks.
-/

public section

namespace Purelib.Integration.Exponential.Program.Source.Observation.Numerical.Points.Cached

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Process
open Purelib.Data.Gaussian
open Purelib.Computation.Query
open Purelib.Integration.Exponential
open Purelib.Integration.Exponential.Real.Observation
open Purelib.Integration.NumericalFrontier
open Purelib.Integration.NumericalFrontier.Common.Observation
open Purelib.Integration.NumericalFrontier.Common.Observation.Independent

variable (depth : Nat) (left : NumericalFrontier (finiteProcess depth))
  (right : NumericalFrontier Horner.Real.source) (leftBank : List (NumericalPoint (finiteProcess depth)))
  (rightBank : List (NumericalPoint Horner.Real.source)) (request : AccuracyRequest)

/-- The exact left selection from its supplied effective finite-source bank. -/
@[expose] def leftChoice (index : Independent.Index left right) :=
  NumericalPoint.selectBank (finiteProcess depth) leftBank (tag depth left right index).val request

/-- The exact right selection from its supplied effective Gaussian-source bank. -/
@[expose] def rightChoice (index : Independent.Index left right) :=
  NumericalPoint.selectBank Horner.Real.source rightBank (tag depth left right index).val request

/-- Assemble the exact bank-selected left point from its returned original source reply. -/
@[expose] def leftSelected (index : Independent.Index left right)
    (reply : (leftChoice depth left right leftBank request index).Reply) :
    Independent.Cache.LeftSelected left right leftBank request index := by
  let child := (Independent.entry left right index).val.child
  let valid := Independent.entryValid left right index
  let choice := leftChoice depth left right leftBank request index
  let selected := choice.resolveWith child le_rfl valid.2.1.le reply
  have same : selected.val = (Independent.Cache.leftPoint left right leftBank request index).val :=
    congrArg Subtype.val (NumericalPoint.selectBank_resolveWith_eq_atCached (finiteProcess depth) leftBank
      child child.start le_rfl valid.2.1.le request reply)
  exact ⟨selected.val, same⟩

/-- Assemble the exact bank-selected right point from its returned Gaussian state and interval. -/
@[expose] def rightSelected (index : Independent.Index left right)
    (reply : (rightChoice depth left right rightBank request index).Reply) :
    Independent.Cache.RightSelected left right rightBank request index := by
  let child := (Independent.entry left right index).val.child
  let valid := Independent.entryValid left right index
  let choice := rightChoice depth left right rightBank request index
  let selected := choice.resolveWith child le_rfl valid.2.1.le reply
  have same : selected.val = (Independent.Cache.rightPoint left right rightBank request index).val :=
    congrArg Subtype.val (NumericalPoint.selectBank_resolveWith_eq_atCached Horner.Real.source rightBank
      child child.start le_rfl valid.2.1.le request reply)
  exact ⟨selected.val, same⟩

/-- Returned finite-source data identify the original bank-selected left point. -/
theorem leftSelected_eq (index : Independent.Index left right)
    (reply : (leftChoice depth left right leftBank request index).Reply) :
    leftSelected depth left right leftBank request index reply =
      ⟨(Independent.Cache.leftPoint left right leftBank request index).val, rfl⟩ := by
  apply Subtype.ext
  exact (leftSelected depth left right leftBank request index reply).property

/-- Returned Gaussian data identify the original bank-selected right point. -/
theorem rightSelected_eq (index : Independent.Index left right)
    (reply : (rightChoice depth left right rightBank request index).Reply) :
    rightSelected depth left right rightBank request index reply =
      ⟨(Independent.Cache.rightPoint left right rightBank request index).val, rfl⟩ := by
  apply Subtype.ext
  exact (rightSelected depth left right rightBank request index reply).property

/-- Forward one mixed query, retaining an absent reply at that query. -/
@[expose] def optionalHandler (depth : Nat) (question : Query) :
    Protocol Query (Option (Reply depth)) (Except Failure (Reply depth)) :=
  (Protocol.query question).map fun returned => match returned with
    | none => .error (.owner question)
    | some reply => .ok reply

/-- Forward one tagged Gaussian operation, checking its outer source owner. -/
@[expose] def optionalGaussianHandler (depth : Nat) (question : Real.Observation.Query) :
    Protocol Query (Option (Reply depth)) (Except Failure Real.Observation.Reply) :=
  (Protocol.query (.inr question)).map fun returned => match returned with
    | none => .error (.owner (.inr question))
    | some (.inl _) => .error (.owner (.inr question))
    | some (.inr reply) => .ok reply

/-- The original indexed common occurrence retained by a pending request. -/
@[expose] def PendingIndex := Independent.Index left right

/-- The exact left observation already returned at this common occurrence. -/
@[expose] def PendingLeft (index : PendingIndex depth left right) :=
  Independent.Cache.LeftSelected left right leftBank request index

/-- The original Gaussian source predecessor at one common occurrence. -/
@[expose] def PendingPrevious (index : PendingIndex depth left right) :=
  (Horner.Real.source (tag depth left right index).val).State

/-- The retained bank chose this exact original Gaussian predecessor. -/
@[expose] def PendingSelected (index : PendingIndex depth left right)
    (previous : PendingPrevious depth left right index) : Prop :=
  rightChoice depth left right rightBank request index = .request previous

/-- The original refinement response returned for a selected predecessor. -/
@[expose] def PendingReturned (index : PendingIndex depth left right)
    (previous : PendingPrevious depth left right index) :=
  Coordinate.Observation.ReturnedState
    (Horner.Real.originalState (tag depth left right index).val (tag depth left right index).property previous)
    request.tolerance request.positive

section
attribute [local irreducible] PendingIndex PendingLeft PendingPrevious PendingSelected PendingReturned

set_option genInjectivity false in
/-- The actual failed Gaussian point request after its refinement was returned. -/
structure Pending (index : PendingIndex depth left right) where
  /-- The exact certified left point already returned at this occurrence. -/
  leftPoint : PendingLeft depth left right leftBank request index
  /-- The exact original source predecessor selected by the retained right bank. -/
  previous : PendingPrevious depth left right index
  /-- The stored predecessor is exactly the actual selected request branch. -/
  selected : PendingSelected depth left right rightBank request index previous
  /-- The exact original Gaussian state already returned by that branch. -/
  next : PendingReturned depth left right request index previous
  /-- The original point, operation or outer-owner failure. -/
  reason : Points.Failure

constructive_injectivity Pending

set_option genInjectivity false in
/-- An invalid common request with optional exact pending Gaussian work. -/
inductive ProgressFailure where
  /-- A source operation failed before a reusable Gaussian refinement was returned. -/
  | source (reason : Points.Failure)
  /-- The specified original occurrence retains the successful Gaussian refinement. -/
  | pending (index : PendingIndex depth left right)
      (receipt : Pending depth left right leftBank rightBank request index)

constructive_injectivity ProgressFailure
end

/-- The enclosing cache failure identifies the same occurrence as a pending receipt. -/
def ProgressFailure.Matches (failed : Independent.Index left right) :
    ProgressFailure depth left right leftBank rightBank request → Prop
  | .source _ => True
  | .pending index _ => index = failed

/-- Original optional replies retain the original mixed source response. -/
theorem optionalHandler_original (depth : Nat) (question : Query) :
    ((optionalHandler depth question).run (fun query => some (original depth query))).value =
      .ok (original depth question) := rfl

/-- Original optional replies retain the original tagged Gaussian response. -/
theorem optionalGaussianHandler_original (depth : Nat) (question : Real.Observation.Query) :
    ((optionalGaussianHandler depth question).run (fun query => some (original depth query))).value =
      .ok (Real.Observation.original question) := rfl

/-- Check one tagged Gaussian reply against its exact rational source owner. -/
@[expose] def checkedPoint (depth : Nat) (point : Real.Observation.Point)
    (operation : Coordinate.Observation.Request Nat) :
    Protocol Query (Option (Reply depth))
      (Except Points.Failure (Coordinate.Observation.Reply (Real.Observation.process point))) :=
  (optionalGaussianHandler depth (point, operation)).map fun result => match result with
    | .error invalid => .error invalid
    | .ok tagged =>
        if same : tagged.1 = point then .ok (same ▸ tagged.2)
        else .error (.gaussian (.point point tagged.1 same))

/-- Check one actual tagged Gaussian operation, retaining every boundary failure as data. -/
@[expose] def checkedGaussian (depth : Nat) (point : Real.Observation.Point)
    (operation : Coordinate.Observation.Request Nat) :
    Protocol Query (Option (Reply depth))
      (Except Points.Failure (Coordinate.Observation.Response (Real.Observation.process point) operation)) :=
  Progress.checkedProtocolWith point (optionalGaussianHandler depth) Points.Failure.gaussian operation

/-- Original mixed replies return the original point-owned Gaussian reply. -/
theorem checkedPoint_original (depth : Nat) (point : Real.Observation.Point)
    (operation : Coordinate.Observation.Request Nat) :
    ((checkedPoint depth point operation).run (fun question => some (original depth question))).value =
      .ok (Coordinate.Observation.original (Real.Observation.process point) operation) := by
  rw [checkedPoint, Protocol.map_run_value, optionalGaussianHandler_original]
  dsimp only [Real.Observation.original]
  rw [dite_eq_left rfl]

/-- Original tagged replies return the exact original checked Gaussian response. -/
theorem checkedGaussian_original (depth : Nat) (point : Real.Observation.Point)
    (operation : Coordinate.Observation.Request Nat) :
    ((checkedGaussian depth point operation).run (fun question => some (original depth question))).value =
      .ok (Coordinate.Observation.original_request (Real.Observation.process point) operation ▸
        (Coordinate.Observation.original (Real.Observation.process point) operation).2) :=
  Progress.checkedProtocolWith_original point (optionalGaussianHandler depth) Points.Failure.gaussian
    operation (fun question => some (original depth question)) (optionalGaussianHandler_original depth)

set_option genInjectivity false in
/-- A cached failure does not identify the requested pending occurrence. -/
inductive PendingAccessFailure where
  /-- No Gaussian refinement had been retained at this failure. -/
  | unavailable (reason : Points.Failure)
  /-- The retained receipt names a different original common occurrence. -/
  | occurrence (reported failed : PendingIndex depth left right) (different : reported ≠ failed)
constructive_injectivity PendingAccessFailure

/-- A pending receipt at the requested occurrence, certified as the cached failure's exact reason. -/
abbrev PendingView (savedLeft : List (NumericalPoint (finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (failure : Cache.Failure left right request
      (ProgressFailure depth left right leftBank rightBank request) savedLeft savedRight)
    (requested : PendingIndex depth left right) :=
  {receipt : Pending depth left right leftBank rightBank request requested //
    failure.reason = .pending requested receipt}

/-- Check the actual retained pending reason and return its receipt at the requested occurrence.

The supplied equality identifies the cached failed occurrence with the requested
one. A missing receipt or a differently reported occurrence remains an error. -/
@[expose] def pendingView (savedLeft : List (NumericalPoint (finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source))
    (failure : Cache.Failure left right request
      (ProgressFailure depth left right leftBank rightBank request) savedLeft savedRight)
    (requested : PendingIndex depth left right) (matching : failure.failed = requested) :
    Except (PendingAccessFailure depth left right)
      (PendingView depth left right leftBank rightBank request savedLeft savedRight failure requested) := by
  exact match found : failure.reason with
  | .source reason => .error (.unavailable reason)
  | .pending index receipt =>
      let sameIndex := instDecidableEqFin (Independent.occurrences left right).length index failure.failed
      @dite _ (index = failure.failed) sameIndex
        (fun same =>
          let aligned := same.trans matching
          .ok ⟨aligned ▸ receipt, by cases aligned; exact found⟩)
        (fun different => .error (.occurrence index failure.failed different))

/-- A sufficient retained finite-source point causes no exact-source operation. -/
theorem left_sufficient (index : Independent.Index left right)
    (retained : {point : NumericalPoint (finiteProcess depth) //
      point.point = (tag depth left right index).val ∧ point.reading.width < request.tolerance})
    (found : NumericalPoint.findSufficient leftBank (tag depth left right index).val request = some retained)
    (oracle : Query → Option (Reply depth)) :
    ((exactSelectionProtocolWith depth (optionalHandler depth) (tag depth left right index).val request
      (leftChoice depth left right leftBank request index)).run oracle).trace = [] := by
  unfold leftChoice
  rw [NumericalPoint.selectBank_sufficient _ _ _ retained found]
  rfl

/-- A sufficient retained numerical point causes no tagged Gaussian operation. -/
theorem right_sufficient (index : Independent.Index left right)
    (retained : {point : NumericalPoint Horner.Real.source //
      point.point = (tag depth left right index).val ∧ point.reading.width < request.tolerance})
    (found : NumericalPoint.findSufficient rightBank (tag depth left right index).val request = some retained)
    (oracle : Query → Option (Reply depth)) :
    ((Progress.selectionProtocolWith (tag depth left right index) (optionalGaussianHandler depth)
      Points.Failure.gaussian request (rightChoice depth left right rightBank request index)).run oracle).trace =
      [] := by
  unfold rightChoice
  rw [NumericalPoint.selectBank_sufficient _ _ _ retained found]
  rfl

/-- Execute a cached Gaussian selection through a finite mixed-source handler.

The returned left point and actual selected predecessor are retained when a
ball read fails after the Gaussian refinement has succeeded. -/
@[expose] def progressSelectionProtocolWith {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth)))
    (index : Independent.Index left right)
    (first : Independent.Cache.LeftSelected left right leftBank request index)
    (choice : NumericalPoint.Selection Horner.Real.source (tag depth left right index).val request)
    (selected : rightChoice depth left right rightBank request index = choice) :
    Protocol OuterQuestion OuterReply
      (Except (ProgressFailure depth left right leftBank rightBank request) choice.Reply) := by
  cases choice with
  | reuse retained same accurate => exact .pure (.ok ())
  | request previous =>
      let point := tag depth left right index
      let state := Horner.Real.originalState point.val point.property previous
      let gaussian (question : Real.Observation.Query) :
          Protocol OuterQuestion OuterReply (Except Points.Failure Real.Observation.Reply) :=
        (handler (.inr question)).map fun result => match result with
          | .error invalid => .error invalid
          | .ok (.inl _) => .error (.owner (.inr question))
          | .ok (.inr reply) => .ok reply
      have chosen : PendingSelected depth left right rightBank request index previous := selected
      exact (Coordinate.Observation.coordinateWithProtocol
        (Progress.checkedProtocolWith point gaussian Points.Failure.gaussian)
        Norm.Coordinates.re_sub_sq_le_basic_normSq state request.tolerance request.positive).map fun result =>
        match result with
        | .error (.refinement invalid) => .error (.source invalid)
        | .error (.ball next invalid) => .error (.pending index ⟨first, previous, chosen, next, invalid⟩)
        | .ok next => .ok (Real.Observation.requestReply point previous request next)

/-- Original mixed-source replies complete the selected Gaussian protocol branch. -/
theorem progressSelectionProtocolWith_original {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth)))
    (index : Independent.Index left right)
    (first : Independent.Cache.LeftSelected left right leftBank request index)
    (choice : NumericalPoint.Selection Horner.Real.source (tag depth left right index).val request)
    (selected : rightChoice depth left right rightBank request index = choice)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original depth question)) :
    ((progressSelectionProtocolWith depth left right leftBank rightBank request handler index first choice
      selected).run oracle).value =
      .ok (Real.Observation.originalSelectionReply (tag depth left right index) request choice) := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      let point := tag depth left right index
      let gaussian (question : Real.Observation.Query) :
          Protocol OuterQuestion OuterReply (Except Points.Failure Real.Observation.Reply) :=
        (handler (.inr question)).map fun result => match result with
          | .error invalid => .error invalid
          | .ok (.inl _) => .error (.owner (.inr question))
          | .ok (.inr reply) => .ok reply
      have gaussianAnswers (question : Real.Observation.Query) :
          ((gaussian question).run oracle).value = .ok (Real.Observation.original question) := by
        dsimp only [gaussian]
        rw [Protocol.map_run_value, answers]
        rfl
      unfold progressSelectionProtocolWith Coordinate.Observation.coordinateWithProtocol
      rw [Protocol.map_run_value, Protocol.bind_run_value,
        Progress.checkedProtocolWith_original _ _ _ _ _ gaussianAnswers]
      dsimp only [Coordinate.Observation.original, Coordinate.Observation.original_request]
      rw [Protocol.map_run_value, Progress.checkedProtocolWith_original _ _ _ _ _ gaussianAnswers]
      apply congrArg Except.ok
      exact Real.Observation.selectionReply_unique _ _ _ _ _

/-- The optional tagged handler records its one original question and reply. -/
theorem optionalGaussianHandler_trace (depth : Nat) (question : Real.Observation.Query)
    (oracle : Query → Option (Reply depth)) :
    ((optionalGaussianHandler depth question).run oracle).trace =
      [⟨.inr question, oracle (.inr question)⟩] := by
  rw [optionalGaussianHandler, Protocol.map_run_trace]
  rfl

/-- A tagged point check records exactly the original requested operation. -/
theorem checkedPoint_trace (depth : Nat) (point : Real.Observation.Point)
    (operation : Coordinate.Observation.Request Nat) (oracle : Query → Option (Reply depth)) :
    ((checkedPoint depth point operation).run oracle).trace =
      [⟨.inr (point, operation), oracle (.inr (point, operation))⟩] := by
  rw [checkedPoint, Protocol.map_run_trace, optionalGaussianHandler_trace]

/-- A checked tagged Gaussian operation records exactly its one requested reply. -/
theorem checkedGaussian_trace (depth : Nat) (point : Real.Observation.Point)
    (operation : Coordinate.Observation.Request (Real.Observation.process point).State)
    (oracle : Query → Option (Reply depth)) :
    ((checkedGaussian depth point operation).run oracle).trace =
      [⟨.inr (point, operation), oracle (.inr (point, operation))⟩] := by
  unfold checkedGaussian Progress.checkedProtocolWith
  rw [Protocol.map_run_trace, optionalGaussianHandler_trace]

/-- Resume the retained Gaussian ball through a finite mixed-source handler. -/
@[expose] def resumePairProtocolWith {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth)))
    (index : Independent.Index left right) (receipt : Pending depth left right leftBank rightBank request index) :
    Protocol OuterQuestion OuterReply
      (Except (Pending depth left right leftBank rightBank request index)
        (Independent.Cache.SelectedPair left right leftBank rightBank request index)) := by
  let point := tag depth left right index
  let previous := Horner.Real.originalState point.val point.property receipt.previous
  let gaussian (question : Real.Observation.Query) :
      Protocol OuterQuestion OuterReply (Except Points.Failure Real.Observation.Reply) :=
    (handler (.inr question)).map fun result => match result with
      | .error invalid => .error invalid
      | .ok (.inl _) => .error (.owner (.inr question))
      | .ok (.inr reply) => .ok reply
  exact (Coordinate.Observation.resumeWithProtocol
    (Progress.checkedProtocolWith point gaussian Points.Failure.gaussian)
    Norm.Coordinates.re_sub_sq_le_basic_normSq previous request.tolerance request.positive receipt.next).map
      fun result => match result with
        | .error (.refinement reason) => .error { receipt with reason := reason }
        | .error (.ball _ reason) => .error { receipt with reason := reason }
        | .ok next =>
            let reply := Real.Observation.requestReply point receipt.previous request next
            let selectedReply : (rightChoice depth left right rightBank request index).Reply :=
              receipt.selected.symm ▸ reply
            .ok (receipt.leftPoint, rightSelected depth left right rightBank request index selectedReply)

/-- Original mixed replies complete the retained pair through its finite ball request. -/
theorem resumePairProtocolWith_original {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth)))
    (index : Independent.Index left right) (receipt : Pending depth left right leftBank rightBank request index)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original depth question)) :
    ((resumePairProtocolWith depth left right leftBank rightBank request handler index receipt).run oracle).value =
      .ok (receipt.leftPoint, ⟨(Independent.Cache.rightPoint left right rightBank request index).val, rfl⟩) := by
  let point := tag depth left right index
  let gaussian (question : Real.Observation.Query) :
      Protocol OuterQuestion OuterReply (Except Points.Failure Real.Observation.Reply) :=
    (handler (.inr question)).map fun result => match result with
      | .error invalid => .error invalid
      | .ok (.inl _) => .error (.owner (.inr question))
      | .ok (.inr reply) => .ok reply
  have gaussianAnswers (question : Real.Observation.Query) :
      ((gaussian question).run oracle).value = .ok (Real.Observation.original question) := by
    dsimp only [gaussian]
    rw [Protocol.map_run_value, answers]
    rfl
  unfold resumePairProtocolWith Coordinate.Observation.resumeWithProtocol
  rw [Protocol.map_run_value, Protocol.map_run_value,
    Progress.checkedProtocolWith_original _ _ _ _ _ gaussianAnswers]
  dsimp only [Coordinate.Observation.original, Coordinate.Observation.original_request,
    Coordinate.Observation.finishBall]
  apply congrArg Except.ok
  apply Prod.ext
  · rfl
  · exact rightSelected_eq depth left right rightBank request index _

/-- The optional finite resumed pair issues exactly its retained ball request. -/
theorem resumePairProtocol_trace (index : Independent.Index left right)
    (receipt : Pending depth left right leftBank rightBank request index) (oracle : Query → Option (Reply depth)) :
    ((resumePairProtocolWith depth left right leftBank rightBank request (fun question =>
      (Protocol.query question).map fun returned => match returned with
        | none => .error (.owner question)
        | some reply => .ok reply) index receipt).run oracle).trace =
      [⟨.inr (tag depth left right index, .ball receipt.next.val),
        oracle (.inr (tag depth left right index, .ball receipt.next.val))⟩] := by
  unfold resumePairProtocolWith Coordinate.Observation.resumeWithProtocol Progress.checkedProtocolWith
  repeat rw [Protocol.map_run_trace]
  rfl

/-- Select the two original cached owners through finite mixed-source requests.

The left request runs first. A right failure retains its returned left point,
the supplied banks and any pending Gaussian refinement at this occurrence. -/
@[expose] def pairProtocolWith {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth)))
    (savedLeft : List (NumericalPoint (finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) (index : Independent.Index left right) :
    Protocol OuterQuestion OuterReply
      (Except (Cache.Failure left right request
        (ProgressFailure depth left right leftBank rightBank request) savedLeft savedRight)
        (Independent.Cache.SelectedPair left right leftBank rightBank request index)) :=
  (exactSelectionProtocolWith depth handler (tag depth left right index).val request
    (leftChoice depth left right leftBank request index)).bind fun first =>
      match first with
      | .error invalid => .pure (.error
          (Cache.Failure.initial left right request savedLeft savedRight index (.source invalid)))
      | .ok reply =>
          let selected := leftSelected depth left right leftBank request index reply
          (progressSelectionProtocolWith depth left right leftBank rightBank request handler index selected
            (rightChoice depth left right rightBank request index) rfl).map fun second =>
              match second with
              | .error invalid => .error (Cache.Failure.afterLeft left right request savedLeft savedRight
                  index invalid selected.val)
              | .ok result => .ok (selected, rightSelected depth left right rightBank request index result)

/-- Check one tagged Gaussian operation while recording its original mixed-source exchange.

The outer forwarder is executed once. Missing replies and wrong source, point
or operation owners remain in the recorded value, so their actual exchange is
retained even when the checked point operation fails. -/
@[expose] def checkedGaussianRecorded {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Real.Observation.Point) (operation : Coordinate.Observation.Request Nat) :
    CheckedRecording OuterQuestion OuterReply Query (Option (Reply depth)) Empty
      (Except Points.Failure (Coordinate.Observation.Response (Real.Observation.process point) operation)) :=
  CheckedRecording.map (fun returned =>
    Progress.checkedReply point Points.Failure.gaussian operation (match returned with
      | none => .error (.owner (.inr (point, operation)))
      | some (.inl _) => .error (.owner (.inr (point, operation)))
      | some (.inr tagged) => .ok tagged))
    (CheckedRecording.query forward (.inr (point, operation)))

/-- Record the retained ball request while preserving the original selected pair and failure receipt. -/
@[expose] def resumePairRecorded {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (index : Independent.Index left right) (receipt : Pending depth left right leftBank rightBank request index) :
    CheckedRecording OuterQuestion OuterReply Query (Option (Reply depth)) Empty
      (Except (Pending depth left right leftBank rightBank request index)
        (Independent.Cache.SelectedPair left right leftBank rightBank request index)) := by
  let point := tag depth left right index
  let previous := Horner.Real.originalState point.val point.property receipt.previous
  exact CheckedRecording.map (fun result => match result with
      | .error (.refinement reason) => .error { receipt with reason := reason }
      | .error (.ball _ reason) => .error { receipt with reason := reason }
      | .ok next =>
          let reply := Real.Observation.requestReply point receipt.previous request next
          let selectedReply : (rightChoice depth left right rightBank request index).Reply :=
            receipt.selected.symm ▸ reply
          .ok (receipt.leftPoint, rightSelected depth left right rightBank request index selectedReply))
    (CheckedRecording.map
      (Coordinate.Observation.finishBall Norm.Coordinates.re_sub_sq_le_basic_normSq previous
        request.tolerance request.positive receipt.next)
      (checkedGaussianRecorded depth forward point (.ball receipt.next.val)))

/-- Recording a Gaussian request retains its complete mixed-source execution.

Each supplied inner answer is the actual optional reply from the forwarding
protocol, including missing, wrongly owned or wrongly tagged replies. -/
theorem checkedGaussianRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Real.Observation.Point) (operation : Coordinate.Observation.Request Nat)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((checkedGaussianRecorded depth forward point operation).run outer).value =
      .ok ((Progress.checkedProtocolWith point (fun question =>
        ((Protocol.query (.inr question)).map fun returned => (match returned with
          | none => .error (.owner (.inr question))
          | some reply => .ok reply : Except Points.Failure (Reply depth))).map fun result => match result with
            | .error invalid => .error invalid
            | .ok (.inl _) => .error (.owner (.inr question))
            | .ok (.inr reply) => .ok reply) Points.Failure.gaussian operation).run inner) := by
  simp only [checkedGaussianRecorded, CheckedRecording.map_run_value,
    CheckedRecording.query_run_value, answers, Progress.checkedProtocolWith]
  dsimp only [Protocol.map, Protocol.bind, Protocol.query, Protocol.pure]
  cases inner (.inr (point, operation)) with
  | none => rfl
  | some reply => cases reply <;> rfl

/-- A Gaussian recording preserves the complete outer forwarding trace. -/
theorem checkedGaussianRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Real.Observation.Point) (operation : Coordinate.Observation.Request Nat)
    (outer : OuterQuestion → OuterReply) :
    ((checkedGaussianRecorded depth forward point operation).run outer).trace =
      ((forward (.inr (point, operation))).run outer).trace := by
  rw [checkedGaussianRecorded, CheckedRecording.map_run_trace, CheckedRecording.query_run_trace]

/-- The Gaussian request's outer exchange corresponds to its retained inner exchange. -/
theorem checkedGaussianRecorded_trace_agreement {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Real.Observation.Point) (operation : Coordinate.Observation.Request Nat)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (translate : Basic.Exchange Query (Option (Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((checkedGaussianRecorded depth forward point operation).run outer).trace =
      ((Progress.checkedProtocolWith point (fun question =>
        ((Protocol.query (.inr question)).map fun returned => (match returned with
          | none => .error (.owner (.inr question))
          | some reply => .ok reply : Except Points.Failure (Reply depth))).map fun result => match result with
            | .error invalid => .error invalid
            | .ok (.inl _) => .error (.owner (.inr question))
            | .ok (.inr reply) => .ok reply) Points.Failure.gaussian operation).run inner).trace.map translate := by
  rw [checkedGaussianRecorded_trace, traces]
  rfl

/-- A resumed pair retains the complete actual finite mixed-source execution. -/
theorem resumePairRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (index : Independent.Index left right) (receipt : Pending depth left right leftBank rightBank request index)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((resumePairRecorded depth left right leftBank rightBank request forward index receipt).run outer).value =
      .ok ((resumePairProtocolWith depth left right leftBank rightBank request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) index receipt).run inner) := by
  unfold resumePairRecorded resumePairProtocolWith Coordinate.Observation.resumeWithProtocol
  apply CheckedRecording.map_run_agreement _ _ _ outer inner
  apply CheckedRecording.map_run_agreement _ _ _ outer inner
  exact checkedGaussianRecorded_run depth forward _ _ outer inner answers

/-- A resumed pair preserves the actual forwarded ball exchange. -/
theorem resumePairRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (index : Independent.Index left right) (receipt : Pending depth left right leftBank rightBank request index)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (translate : Basic.Exchange Query (Option (Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((resumePairRecorded depth left right leftBank rightBank request forward index receipt).run outer).trace =
      ((resumePairProtocolWith depth left right leftBank rightBank request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) index receipt).run inner).trace.map translate := by
  unfold resumePairRecorded resumePairProtocolWith Coordinate.Observation.resumeWithProtocol
  apply CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
  apply CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
  exact checkedGaussianRecorded_trace_agreement depth forward _ _ outer inner translate traces

/-- Select an exact finite-source point while recording its original mixed-source exchange. -/
@[expose] def exactSelectionRecorded {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Purelib.Data.Rat.Fraction.Rational) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection (finiteProcess depth) point request) :
    CheckedRecording OuterQuestion OuterReply Query (Option (Reply depth)) Empty
      (Except Points.Failure choice.Reply) := by
  cases choice with
  | reuse retained same accurate => exact CheckedRecording.pure (.ok ())
  | request previous =>
      exact CheckedRecording.map (fun returned => match returned with
        | none => .error (.owner (.inl point))
        | some (.inr _) => .error (.owner (.inl point))
        | some (.inl observed) =>
            if same : observed.point = point then .ok (exactReply depth point request previous observed same)
            else .error (.tag point observed.point same)) (CheckedRecording.query forward (.inl point))

/-- Recording an exact selection retains the complete finite mixed-source execution.

The supplied inner answers agree with the actual forwarding result. The
recorded execution includes a missing or incorrectly tagged reply even when
the selection fails. -/
theorem exactSelectionRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Purelib.Data.Rat.Fraction.Rational) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection (finiteProcess depth) point request)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((exactSelectionRecorded depth forward point request choice).run outer).value =
      .ok ((exactSelectionProtocolWith depth (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) point request choice).run inner) := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      simp only [exactSelectionRecorded, exactSelectionProtocolWith, CheckedRecording.map_run_value,
        CheckedRecording.query_run_value, answers]
      dsimp only [Protocol.map, Protocol.bind, Protocol.query, Protocol.pure]
      cases result : inner (.inl point) with
      | none => rfl
      | some reply =>
          cases reply <;> rfl

/-- An exact selection either forwards once or preserves an empty outer trace. -/
theorem exactSelectionRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Purelib.Data.Rat.Fraction.Rational) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection (finiteProcess depth) point request)
    (outer : OuterQuestion → OuterReply) :
    ((exactSelectionRecorded depth forward point request choice).run outer).trace =
      match choice with
      | .reuse _ _ _ => []
      | .request _ => ((forward (.inl point)).run outer).trace := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      rw [exactSelectionRecorded, CheckedRecording.map_run_trace, CheckedRecording.query_run_trace]

/-- The exact selection's outer exchanges correspond to its retained inner exchanges. -/
theorem exactSelectionRecorded_trace_agreement {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (point : Purelib.Data.Rat.Fraction.Rational) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection (finiteProcess depth) point request)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (translate : Basic.Exchange Query (Option (Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((exactSelectionRecorded depth forward point request choice).run outer).trace =
      ((exactSelectionProtocolWith depth (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) point request choice).run inner).trace.map translate := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      rw [exactSelectionRecorded_trace, traces]
      rfl

/-- Select the actual Gaussian branch while recording every forwarded mixed-source exchange.

The ball operation follows only the returned refinement, and a failed ball
retains that refinement and the already selected original left point. -/
@[expose] def progressSelectionRecorded {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (index : Independent.Index left right)
    (first : Independent.Cache.LeftSelected left right leftBank request index)
    (choice : NumericalPoint.Selection Horner.Real.source (tag depth left right index).val request)
    (selected : rightChoice depth left right rightBank request index = choice) :
    CheckedRecording OuterQuestion OuterReply Query (Option (Reply depth)) Empty
      (Except (ProgressFailure depth left right leftBank rightBank request) choice.Reply) := by
  cases choice with
  | reuse retained same accurate => exact CheckedRecording.pure (.ok ())
  | request previous =>
      let point := tag depth left right index
      let state := Horner.Real.originalState point.val point.property previous
      have chosen : PendingSelected depth left right rightBank request index previous := selected
      exact CheckedRecording.map (fun result => match result with
        | .error (.refinement invalid) => .error (.source invalid)
        | .error (.ball next invalid) => .error (.pending index ⟨first, previous, chosen, next, invalid⟩)
        | .ok next => .ok (Real.Observation.requestReply point previous request next))
        (CheckedRecording.bind
          (checkedGaussianRecorded depth forward point
            (Coordinate.Observation.refinementRequest state request.tolerance request.positive)) fun refined =>
          match refined with
          | .error invalid => CheckedRecording.pure (.error (.refinement invalid))
          | .ok next => CheckedRecording.map
              (Coordinate.Observation.finishBall Norm.Coordinates.re_sub_sq_le_basic_normSq
                state request.tolerance request.positive next)
              (checkedGaussianRecorded depth forward point (.ball next.val)))

/-- A recorded Gaussian selection matches the complete finite mixed-source execution.

The original optional replies are retained in order, including a failure after
the actual refinement has been returned. -/
theorem progressSelectionRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (index : Independent.Index left right)
    (first : Independent.Cache.LeftSelected left right leftBank request index)
    (choice : NumericalPoint.Selection Horner.Real.source (tag depth left right index).val request)
    (selected : rightChoice depth left right rightBank request index = choice)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((progressSelectionRecorded depth left right leftBank rightBank request forward index first choice selected).run
      outer).value =
      .ok ((progressSelectionProtocolWith depth left right leftBank rightBank request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) index first choice selected).run inner) := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      simp only [progressSelectionRecorded, progressSelectionProtocolWith]
      apply CheckedRecording.map_run_agreement _ _ _ outer inner
      unfold Coordinate.Observation.coordinateWithProtocol
      apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner
        (checkedGaussianRecorded_run depth forward _ _ outer inner answers)
      split
      next result =>
        rw [result]
        rfl
      next result =>
        rw [result]
        exact CheckedRecording.map_run_agreement _ _ _ outer inner
          (checkedGaussianRecorded_run depth forward _ _ outer inner answers)

/-- The Gaussian selection preserves the ordered forwarded exchanges through either failure. -/
theorem progressSelectionRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (index : Independent.Index left right)
    (first : Independent.Cache.LeftSelected left right leftBank request index)
    (choice : NumericalPoint.Selection Horner.Real.source (tag depth left right index).val request)
    (selected : rightChoice depth left right rightBank request index = choice)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (translate : Basic.Exchange Query (Option (Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((progressSelectionRecorded depth left right leftBank rightBank request forward index first choice selected).run
      outer).trace =
      ((progressSelectionProtocolWith depth left right leftBank rightBank request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) index first choice selected).run inner).trace.map translate := by
  cases choice with
  | reuse retained same accurate => rfl
  | request previous =>
      simp only [progressSelectionRecorded, progressSelectionProtocolWith]
      apply CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
      unfold Coordinate.Observation.coordinateWithProtocol
      apply CheckedRecording.bind_run_trace_agreement _ _ _ _ outer inner translate
        (checkedGaussianRecorded_run depth forward _ _ outer inner answers)
        (checkedGaussianRecorded_trace_agreement depth forward _ _ outer inner translate traces)
      split
      next result =>
        rw [result]
        rfl
      next result =>
        rw [result]
        exact CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
          (checkedGaussianRecorded_trace_agreement depth forward _ _ outer inner translate traces)

/-- Record the two actual cached point selections in their original order. -/
@[expose] def pairRecorded {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (savedLeft : List (NumericalPoint (finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) (index : Independent.Index left right) :
    CheckedRecording OuterQuestion OuterReply Query (Option (Reply depth)) Empty
      (Except (Cache.Failure left right request
        (ProgressFailure depth left right leftBank rightBank request) savedLeft savedRight)
        (Independent.Cache.SelectedPair left right leftBank rightBank request index)) :=
  CheckedRecording.bind (exactSelectionRecorded depth forward (tag depth left right index).val request
    (leftChoice depth left right leftBank request index)) fun first => match first with
    | .error invalid => CheckedRecording.pure (.error
        (Cache.Failure.initial left right request savedLeft savedRight index (.source invalid)))
    | .ok reply =>
        let selected := leftSelected depth left right leftBank request index reply
        CheckedRecording.map (fun second => match second with
          | .error invalid => .error (Cache.Failure.afterLeft left right request savedLeft savedRight
              index invalid selected.val)
          | .ok result => .ok (selected, rightSelected depth left right rightBank request index result))
          (progressSelectionRecorded depth left right leftBank rightBank request forward index selected
            (rightChoice depth left right rightBank request index) rfl)

/-- A recorded cached pair matches its complete finite mixed-source execution.

The comparison retains the first point, the actual second-point result and
the original ordered optional replies, including a stopped request. -/
theorem pairRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (savedLeft : List (NumericalPoint (finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) (index : Independent.Index left right)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((pairRecorded depth left right leftBank rightBank request forward savedLeft savedRight index).run outer).value =
      .ok ((pairProtocolWith depth left right leftBank rightBank request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) savedLeft savedRight index).run inner) := by
  unfold pairRecorded pairProtocolWith
  apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner
    (exactSelectionRecorded_run depth forward _ _ _ outer inner answers)
  split
  next => rfl
  next =>
    exact CheckedRecording.map_run_agreement _ _ _ outer inner
      (progressSelectionRecorded_run depth left right leftBank rightBank request forward index _ _ rfl
        outer inner answers)

/-- The cached pair preserves its complete ordered forwarded exchanges. -/
theorem pairRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (savedLeft : List (NumericalPoint (finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) (index : Independent.Index left right)
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (translate : Basic.Exchange Query (Option (Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((pairRecorded depth left right leftBank rightBank request forward savedLeft savedRight index).run outer).trace =
      ((pairProtocolWith depth left right leftBank rightBank request (fun question =>
        (Protocol.query question).map fun returned => match returned with
          | none => .error (.owner question)
          | some reply => .ok reply) savedLeft savedRight index).run inner).trace.map translate := by
  unfold pairRecorded pairProtocolWith
  apply CheckedRecording.bind_run_trace_agreement _ _ _ _ outer inner translate
    (exactSelectionRecorded_run depth forward _ _ _ outer inner answers)
    (exactSelectionRecorded_trace_agreement depth forward _ _ _ outer inner translate traces)
  split
  next => rfl
  next =>
    exact CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
      (progressSelectionRecorded_trace depth left right leftBank rightBank request forward index _ _ rfl
        outer inner translate answers traces)

/-- Original mixed replies return the actual two selected bank owners through the finite protocol. -/
theorem pairProtocolWith_original {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth)))
    (savedLeft : List (NumericalPoint (finiteProcess depth)))
    (savedRight : List (NumericalPoint Horner.Real.source)) (index : Independent.Index left right)
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original depth question)) :
    ((pairProtocolWith depth left right leftBank rightBank request handler savedLeft savedRight index).run
      oracle).value =
      .ok (⟨(Independent.Cache.leftPoint left right leftBank request index).val, rfl⟩,
        ⟨(Independent.Cache.rightPoint left right rightBank request index).val, rfl⟩) := by
  unfold pairProtocolWith
  rw [Protocol.bind_run_value, exactSelectionProtocolWith_original _ _ _ _ _ _ answers]
  dsimp only
  rw [Protocol.map_run_value, progressSelectionProtocolWith_original _ _ _ _ _ _ _ _ _ _ _ _ answers]
  apply congrArg Except.ok
  apply Prod.ext
  · exact leftSelected_eq depth left right leftBank request index _
  · exact rightSelected_eq depth left right rightBank request index _

/-- Observe the common refinement through finite mixed-source point requests.

The two effective original banks are formed once and supplied unchanged to
every occurrence. A stopped batch retains its certified prefix and actual
point failure, including any pending refinement and partially returned bank. -/
@[expose] def computationProgressProtocolWith {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth))) :=
  let actualLeft := Independent.Cache.leftAvailable left leftBank
  let actualRight := Independent.Cache.rightAvailable right rightBank
  (Protocol.certifiedBatchProgress (Independent.Cache.originalChild left right actualLeft actualRight request)
    (Independent.Cache.SelectedPair left right actualLeft actualRight request)
    (Independent.Cache.returnedChild left right actualLeft actualRight request)
    (Independent.Cache.returnedChild_eq left right actualLeft actualRight request)
    (fun index points failure => Cache.Failure.prepend left right actualLeft actualRight request
      leftBank rightBank index points failure)
    (pairProtocolWith depth left right actualLeft actualRight request handler leftBank rightBank)
    (Purelib.Data.List.indices (Independent.occurrences left right))).map fun returned =>
      returned.map (Independent.Cache.assemble left right actualLeft actualRight request)

/-- Observe common points through the original optional mixed-source interface.

An absent reply is recorded as the original source-owner failure at its query. -/
@[expose] def computationProgress :=
  computationProgressProtocolWith depth left right leftBank rightBank request fun question =>
    (Protocol.query question).map fun returned => match returned with
      | none => .error (.owner question)
      | some reply => .ok reply

/-- Observe common occurrences while retaining both mixed and forwarded exchanges.

The actual effective banks are formed once. Every forwarded point request is
recorded with its original optional reply, including the request that fails. -/
@[expose] def computationProgressRecorded {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth)))) :=
  let actualLeft := Independent.Cache.leftAvailable left leftBank
  let actualRight := Independent.Cache.rightAvailable right rightBank
  CheckedRecording.map
    (fun returned => returned.map (Independent.Cache.assemble left right actualLeft actualRight request))
    (CheckedRecording.certifiedBatchProgress (Independent.Cache.originalChild left right actualLeft actualRight request)
      (Independent.Cache.SelectedPair left right actualLeft actualRight request)
      (Independent.Cache.returnedChild left right actualLeft actualRight request)
      (Independent.Cache.returnedChild_eq left right actualLeft actualRight request)
      (fun index points failure => Cache.Failure.prepend left right actualLeft actualRight request
        leftBank rightBank index points failure)
      (pairRecorded depth left right actualLeft actualRight request forward leftBank rightBank)
      (Purelib.Data.List.indices (Independent.occurrences left right)))

/-- Recorded common observations match the complete finite mixed-source execution.

This includes the returned readings or stopped prefix and the ordered inner
exchanges, provided each forwarded reply agrees with the supplied inner oracle. -/
theorem computationProgressRecorded_run {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((computationProgressRecorded depth left right leftBank rightBank request forward).run outer).value =
      .ok ((computationProgress depth left right leftBank rightBank request).run inner) := by
  unfold computationProgressRecorded computationProgress computationProgressProtocolWith
  apply CheckedRecording.map_run_agreement _ _ _ outer inner
  apply CheckedRecording.certifiedBatchProgress_run
  intro index
  exact pairRecorded_run depth left right _ _ request forward leftBank rightBank index outer inner answers

/-- Recorded common observations preserve every forwarded exchange in occurrence order. -/
theorem computationProgressRecorded_trace {OuterQuestion OuterReply : Type}
    (forward : Query → Protocol OuterQuestion OuterReply (Except Empty (Option (Reply depth))))
    (outer : OuterQuestion → OuterReply) (inner : Query → Option (Reply depth))
    (translate : Basic.Exchange Query (Option (Reply depth)) → Basic.Exchange OuterQuestion OuterReply)
    (answers : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (traces : ∀ question, ((forward question).run outer).trace = [translate ⟨question, inner question⟩]) :
    ((computationProgressRecorded depth left right leftBank rightBank request forward).run outer).trace =
      ((computationProgress depth left right leftBank rightBank request).run inner).trace.map translate := by
  unfold computationProgressRecorded computationProgress computationProgressProtocolWith
  apply CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
  apply CheckedRecording.certifiedBatchProgress_trace _ _ _ _ _ _ _ outer inner translate
  · intro index
    exact pairRecorded_run depth left right _ _ request forward leftBank rightBank index outer inner answers
  · intro index
    exact pairRecorded_trace depth left right _ _ request forward leftBank rightBank index outer inner translate
      answers traces

/-- Original mixed replies return the actual bank-selected common readings through the finite protocol. -/
theorem computationProgressProtocolWith_original {OuterQuestion OuterReply : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Points.Failure (Reply depth)))
    (oracle : OuterQuestion → OuterReply)
    (answers : ∀ question, ((handler question).run oracle).value = .ok (original depth question)) :
    let actualLeft := Independent.Cache.leftAvailable left leftBank
    let actualRight := Independent.Cache.rightAvailable right rightBank
    ((computationProgressProtocolWith depth left right leftBank rightBank request handler).run oracle).value =
      .ok (NumericalFrontier.Common.Cache.commonReadings left right actualLeft actualRight request) := by
  let actualLeft := Independent.Cache.leftAvailable left leftBank
  let actualRight := Independent.Cache.rightAvailable right rightBank
  change ((computationProgressProtocolWith depth left right leftBank rightBank request handler).run oracle).value = _
  unfold computationProgressProtocolWith
  rw [Protocol.map_run_value,
    Protocol.certifiedBatchProgress_original (Independent.Cache.originalChild left right actualLeft actualRight request)
      (Independent.Cache.SelectedPair left right actualLeft actualRight request)
      (Independent.Cache.returnedChild left right actualLeft actualRight request)
      (Independent.Cache.returnedChild_eq left right actualLeft actualRight request)
      (fun index points failure => Cache.Failure.prepend left right actualLeft actualRight request
        leftBank rightBank index points failure)
      (pairProtocolWith depth left right actualLeft actualRight request handler leftBank rightBank)
      oracle
      (fun index => (⟨(Independent.Cache.leftPoint left right actualLeft request index).val, rfl⟩,
        ⟨(Independent.Cache.rightPoint left right actualRight request index).val, rfl⟩))
      (pairProtocolWith_original depth left right actualLeft actualRight request handler leftBank rightBank ·
        oracle answers)]
  apply congrArg Except.ok
  exact Independent.Cache.assemble_eq left right actualLeft actualRight request _

/-- Original optional replies return the original bank-selected common readings. -/
theorem computationProgress_original :
    let actualLeft := Independent.Cache.leftAvailable left leftBank
    let actualRight := Independent.Cache.rightAvailable right rightBank
    ((computationProgress depth left right leftBank rightBank request).run
      (fun question => some (original depth question))).value =
      .ok (NumericalFrontier.Common.Cache.commonReadings left right actualLeft actualRight request) := by
  unfold computationProgress
  apply computationProgressProtocolWith_original
  intro question
  rfl

/-- Observe the original common refinement, projecting only the batch wrapper on failure. -/
@[expose] def computation :=
  (computationProgress depth left right leftBank rightBank request).map fun returned =>
    returned.mapError (fun stopped => stopped.reason)

/-- The projected original computation returns the same actual two-bank readings. -/
theorem computation_original :
    let actualLeft := Independent.Cache.leftAvailable left leftBank
    let actualRight := Independent.Cache.rightAvailable right rightBank
    ((computation depth left right leftBank rightBank request).run
      (fun question => some (original depth question))).value =
        .ok (NumericalFrontier.Common.Cache.commonReadings left right actualLeft actualRight request) := by
  unfold computation
  rw [Protocol.map_run_value, computationProgress_original]
  rfl

/-- Exact replay preserves a retained certified prefix and the actual first failure. -/
theorem progress_replay (oracle : Query → Option (Reply depth)) :
    let program := computationProgress depth left right leftBank rightBank request
    program.replayExact (program.run oracle).trace = .ok (program.run oracle).value :=
  (computationProgress depth left right leftBank rightBank request).replayExact_run oracle

/-- Exact replay preserves the actual returned common readings or first failure and its saved work. -/
theorem replay (oracle : Query → Option (Reply depth)) :
    let program := computation depth left right leftBank rightBank request
    program.replayExact (program.run oracle).trace = .ok (program.run oracle).value :=
  (computation depth left right leftBank rightBank request).replayExact_run oracle

/-- Replies outside the executed mixed common trace preserve the complete result and trace. -/
theorem payload_erasure (oracle : Query → Option (Reply depth)) {Payload : Type} (payload : Payload)
    (outside : Payload → Query → Option (Reply depth)) :
    let program := computation depth left right leftBank rightBank request
    program.run (Boundary.Trace.overlay (program.run oracle).trace (outside payload)) = program.run oracle :=
  (computation depth left right leftBank rightBank request).annotation_erasure oracle payload outside

end Purelib.Integration.Exponential.Program.Source.Observation.Numerical.Points.Cached

end
