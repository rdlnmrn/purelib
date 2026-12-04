module

public import Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous
public import Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation
public import Purelib.Integration.Polynomial.Gaussian.Partition.Compiled
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing the original ordered polynomial path

Every question retains its original segment occurrence and coordinate. The
requests follow the original additive bound process, including the recursive
halving of each supplied rational accuracy demand.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation

universe u

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic
open Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation
  (originalReply realConstruction imaginaryConstruction realConstruction_original imaginaryConstruction_original
    realModulus imaginaryModulus realPreparation imaginaryPreparation checkRealReply checkImaginaryReply)
open Purelib.Integration.Polynomial.Gaussian.Partition.Continuous.Observation
  renaming Reply → SegmentReply, Failure → SegmentFailure
open Purelib.Integration.SourceFrontier.Continuous
open Purelib.Integration.SourceFrontier.Continuous.Observation

/-- The exact half-tolerance used by each original additive bound process. -/
@[expose] def half (request : AccuracyRequest) : AccuracyRequest :=
  ⟨request.tolerance / 2, Fraction.Order.Field.div_pos_direct request.positive (by decide)⟩

/-- A saved real-coordinate state of the original ordered source path. -/
abbrev RealState (source : Source.PolynomialPath) := (boundProcess source).State

/-- A saved imaginary-coordinate state of the original ordered source path. -/
abbrev ImaginaryState (source : Source.PolynomialPath) := (imaginaryBoundProcess source).State

/-- A question for both coordinates of one original polynomial segment. -/
abbrev SegmentQuery (source : PolynomialSegment) (realRequest imaginaryRequest : AccuracyRequest) :=
  Partition.Continuous.Observation.Query source realRequest imaginaryRequest

/-- A question retains the source segment's exact occurrence and coordinate. -/
@[expose] def Query : Source.PolynomialPath → AccuracyRequest → AccuracyRequest → Type
  | [], _, _ => Empty
  | source :: remaining, realRequest, imaginaryRequest =>
      Sum (SegmentQuery source (half realRequest) (half imaginaryRequest))
        (Query remaining (half realRequest) (half imaginaryRequest))

/-- A reply retains the source segment occurrence and its original coordinate owner. -/
@[expose] def Reply : Source.PolynomialPath → Type
  | [] => Empty
  | source :: remaining => Sum (SegmentReply source) (Reply remaining)

/-- Equality of displayed path questions is executable from their finite indices. -/
@[expose] def queryDecidableEq : ∀ (source : Source.PolynomialPath) (realRequest imaginaryRequest : AccuracyRequest),
    DecidableEq (Query source realRequest imaginaryRequest)
  | [], _, _ => fun question => nomatch question
  | source :: remaining, realRequest, imaginaryRequest => by
      change DecidableEq (Sum (SegmentQuery source (half realRequest)
        (half imaginaryRequest)) (Query remaining (half realRequest) (half imaginaryRequest)))
      letI := queryDecidableEq remaining (half realRequest) (half imaginaryRequest)
      infer_instance

/-- Path-question equality uses the retained finite source occurrence. -/
instance (source : Source.PolynomialPath) (realRequest imaginaryRequest : AccuracyRequest) :
    DecidableEq (Query source realRequest imaginaryRequest) := queryDecidableEq source realRequest imaginaryRequest

set_option genInjectivity false in
/-- A failed ordered-path request records the actual owner mismatch or segment obstruction. -/
inductive Failure : (source : Source.PolynomialPath) → AccuracyRequest → AccuracyRequest → Type where
  /-- A reply belongs to a different source-segment occurrence. -/
  | owner {source realRequest imaginaryRequest} (question : Query source realRequest imaginaryRequest) :
      Failure source realRequest imaginaryRequest
  /-- The head segment's original coordinate request failed. -/
  | head {source remaining realRequest imaginaryRequest}
      (invalid : SegmentFailure source (half realRequest) (half imaginaryRequest)) :
      Failure (source :: remaining) realRequest imaginaryRequest
  /-- A request in the original remaining path failed. -/
  | tail {source remaining realRequest imaginaryRequest}
      (invalid : Failure remaining (half realRequest) (half imaginaryRequest)) :
      Failure (source :: remaining) realRequest imaginaryRequest

constructive_injectivity Failure

/-- Each original segment answers its own retained path occurrence. -/
@[expose] def pathReply : ∀ (source : Source.PolynomialPath) (realRequest imaginaryRequest : AccuracyRequest),
    Query source realRequest imaginaryRequest → Reply source
  | [], _, _, question => nomatch question
  | source :: _, realRequest, imaginaryRequest, .inl question =>
      .inl (originalReply source (half realRequest) (half imaginaryRequest) question)
  | _ :: remaining, realRequest, imaginaryRequest, .inr question =>
      .inr (pathReply remaining (half realRequest) (half imaginaryRequest) question)

/-- Check that a reply belongs to the displayed head-segment occurrence. -/
@[expose] def checkHeadReply (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : SegmentQuery source (half realRequest) (half imaginaryRequest))
    (reply : Reply (source :: remaining)) :
    Except (Failure (source :: remaining) realRequest imaginaryRequest)
      (SegmentReply source) :=
  match reply with
  | .inl point => .ok point
  | .inr _ => .error (.owner (.inl question))

/-- Check that a reply belongs to the displayed remaining-path occurrence. -/
@[expose] def checkTailReply (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : Query remaining (half realRequest) (half imaginaryRequest))
    (reply : Reply (source :: remaining)) :
    Except (Failure (source :: remaining) realRequest imaginaryRequest) (Reply remaining) :=
  match reply with
  | .inl _ => .error (.owner (.inr question))
  | .inr point => .ok point

/-- Display a head-segment question and reject a reply from a different path occurrence. -/
@[expose] def headHandler (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : SegmentQuery source (half realRequest) (half imaginaryRequest)) :
    Protocol (Query (source :: remaining) realRequest imaginaryRequest) (Reply (source :: remaining))
      (Except (Failure (source :: remaining) realRequest imaginaryRequest)
        (SegmentReply source)) :=
  (Protocol.query (.inl question)).map (checkHeadReply source remaining realRequest imaginaryRequest question)

/-- Display a tail question and reject a reply from the head occurrence. -/
@[expose] def tailHandler (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : Query remaining (half realRequest) (half imaginaryRequest)) :
    Protocol (Query (source :: remaining) realRequest imaginaryRequest) (Reply (source :: remaining))
      (Except (Failure (source :: remaining) realRequest imaginaryRequest) (Reply remaining)) :=
  (Protocol.query (.inr question)).map (checkTailReply source remaining realRequest imaginaryRequest question)

/-- Check the occurrence and coordinate owners of a real-source reply. -/
@[expose] def checkRealPoint (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : Continuation.Query (realPreparation source (half realRequest)))
    (reply : Reply (source :: remaining)) :
    Except (Failure (source :: remaining) realRequest imaginaryRequest)
      (SourcePoint (Partition.Continuous.projected source).eval) :=
  (checkHeadReply source remaining realRequest imaginaryRequest (.inl question) reply).bind fun point =>
    (checkRealReply source (half realRequest) (half imaginaryRequest)
      question point).mapError Failure.head

/-- Check the occurrence and coordinate owners of an imaginary-source reply. -/
@[expose] def checkImaginaryPoint (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : Continuation.Query (imaginaryPreparation source (half imaginaryRequest)))
    (reply : Reply (source :: remaining)) :
    Except (Failure (source :: remaining) realRequest imaginaryRequest)
      (SourcePoint (Partition.Continuous.projectedIm source).eval) :=
  (checkHeadReply source remaining realRequest imaginaryRequest (.inr question) reply).bind fun point =>
    (checkImaginaryReply source (half realRequest) (half imaginaryRequest)
      question point).mapError Failure.head

/-- Validate one actual returned reply within the supplied query effect. -/
@[expose] def checkedQuery {M : Type → Type u} [Monad M] {Question Answer Value Error Invalid : Type}
    (query : Question → M (Except Error Answer)) (question : Question)
    (check : Answer → Except Invalid Value) (embed : Invalid → Error) :
    ExceptT Error M Value :=
  ExceptT.mk ((fun result => result.bind fun reply => (check reply).mapError embed) <$> query question)

/-- Resume real-coordinate histories through one finite checked query effect.

The original segment list determines recursion and each exact half-tolerance.
Owner failures and source obstructions stop before any later occurrence. -/
@[expose] def realWithQuery {M : Type → Type u} [Monad M] {Error : Type} :
    ∀ (source : Source.PolynomialPath) (_state : RealState source)
      (realRequest imaginaryRequest : AccuracyRequest)
      (_embed : Failure source realRequest imaginaryRequest → Error)
      (_query : Query source realRequest imaginaryRequest → M (Except Error (Reply source))),
      M (Except Error (RealState source))
  | [], state, _, _, _, _ => pure (.ok state)
  | source :: remaining, state, realRequest, imaginaryRequest, embed, query => do
      let first ← (Continuation.historyWithQuery (realModulus source) state.1 (half realRequest)
        (fun question => checkedQuery query (.inl (.inl question))
          (checkRealPoint source remaining realRequest imaginaryRequest question) embed)).run
      match first with
      | .error invalid => pure (.error invalid)
      | .ok (.error invalid) => pure (.error (embed (.head (.real invalid))))
      | .ok (.ok nextHead) =>
          (fun result => result.map fun nextTail => (nextHead, nextTail)) <$>
            realWithQuery remaining state.2 (half realRequest) (half imaginaryRequest)
              (fun invalid => embed (.tail invalid))
              (fun question => (checkedQuery query (.inr question)
                (checkTailReply source remaining realRequest imaginaryRequest question) embed).run)

/-- Resume imaginary-coordinate histories through one finite checked query effect. -/
@[expose] def imaginaryWithQuery {M : Type → Type u} [Monad M] {Error : Type} :
    ∀ (source : Source.PolynomialPath) (_state : ImaginaryState source)
      (realRequest imaginaryRequest : AccuracyRequest)
      (_embed : Failure source realRequest imaginaryRequest → Error)
      (_query : Query source realRequest imaginaryRequest → M (Except Error (Reply source))),
      M (Except Error (ImaginaryState source))
  | [], state, _, _, _, _ => pure (.ok state)
  | source :: remaining, state, realRequest, imaginaryRequest, embed, query => do
      let first ← (Continuation.historyWithQuery (imaginaryModulus source) state.1 (half imaginaryRequest)
        (fun question => checkedQuery query (.inl (.inr question))
          (checkImaginaryPoint source remaining realRequest imaginaryRequest question) embed)).run
      match first with
      | .error invalid => pure (.error invalid)
      | .ok (.error invalid) => pure (.error (embed (.head (.imaginary invalid))))
      | .ok (.ok nextHead) =>
          (fun result => result.map fun nextTail => (nextHead, nextTail)) <$>
            imaginaryWithQuery remaining state.2 (half realRequest) (half imaginaryRequest)
              (fun invalid => embed (.tail invalid))
              (fun question => (checkedQuery query (.inr question)
                (checkTailReply source remaining realRequest imaginaryRequest question) embed).run)

/-- Request the real path followed by the imaginary path through the supplied effect.

Both coordinates retain their original saved histories, request allocation,
actual returned points and first typed obstruction. -/
@[expose] def computationWithQuery {M : Type → Type u} [Monad M]
    (source : Source.PolynomialPath) (real : RealState source) (imaginary : ImaginaryState source)
    (realRequest imaginaryRequest : AccuracyRequest)
    (query : Query source realRequest imaginaryRequest → M (Reply source)) :
    M (Except (Failure source realRequest imaginaryRequest) (RealState source × ImaginaryState source)) := do
  let checked := fun question => Except.ok <$> query question
  let first ← realWithQuery source real realRequest imaginaryRequest id checked
  match first with
  | .error invalid => pure (.error invalid)
  | .ok nextReal =>
      (fun result => result.map fun nextImaginary => (nextReal, nextImaginary)) <$>
        imaginaryWithQuery source imaginary realRequest imaginaryRequest id checked

/-- Resume every original real-coordinate segment history in source order. -/
@[expose] def realComputation (source : Source.PolynomialPath) (state : RealState source)
    (realRequest imaginaryRequest : AccuracyRequest) :
    Protocol (Query source realRequest imaginaryRequest) (Reply source)
      (Except (Failure source realRequest imaginaryRequest) (RealState source)) :=
  realWithQuery source state realRequest imaginaryRequest id (fun question => (Protocol.query question).map Except.ok)

/-- Resume every original imaginary-coordinate segment history in source order. -/
@[expose] def imaginaryComputation (source : Source.PolynomialPath) (state : ImaginaryState source)
    (realRequest imaginaryRequest : AccuracyRequest) :
    Protocol (Query source realRequest imaginaryRequest) (Reply source)
      (Except (Failure source realRequest imaginaryRequest) (ImaginaryState source)) :=
  imaginaryWithQuery source state realRequest imaginaryRequest id
    (fun question => (Protocol.query question).map Except.ok)

/-- Request the original real path followed by the original imaginary path. -/
@[expose] def computation (source : Source.PolynomialPath) (real : RealState source)
    (imaginary : ImaginaryState source) (realRequest imaginaryRequest : AccuracyRequest) :
    Protocol (Query source realRequest imaginaryRequest) (Reply source)
      (Except (Failure source realRequest imaginaryRequest) (RealState source × ImaginaryState source)) :=
  computationWithQuery source real imaginary realRequest imaginaryRequest Protocol.query

/-- Forward the original path queries and retain their complete actual execution. -/
@[expose] def computationRecordedWith {OuterQuestion OuterReply Transport : Type}
    (source : Source.PolynomialPath) (real : RealState source) (imaginary : ImaginaryState source)
    (realRequest imaginaryRequest : AccuracyRequest)
    (forward : Query source realRequest imaginaryRequest →
      Protocol OuterQuestion OuterReply (Except Transport (Reply source))) :
    CheckedRecording OuterQuestion OuterReply (Query source realRequest imaginaryRequest) (Reply source) Transport
      (Except (Failure source realRequest imaginaryRequest) (RealState source × ImaginaryState source)) :=
  computationWithQuery source real imaginary realRequest imaginaryRequest (CheckedRecording.query forward)

/-- The head handler returns the exact original segment's reply. -/
theorem headHandler_original (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : SegmentQuery source (half realRequest) (half imaginaryRequest)) :
    ((headHandler source remaining realRequest imaginaryRequest question).run
      (pathReply (source :: remaining) realRequest imaginaryRequest)).value =
      .ok (originalReply source (half realRequest) (half imaginaryRequest) question) := rfl

/-- The tail handler returns the exact original remaining path's reply. -/
theorem tailHandler_original (source : PolynomialSegment) (remaining : Source.PolynomialPath)
    (realRequest imaginaryRequest : AccuracyRequest)
    (question : Query remaining (half realRequest) (half imaginaryRequest)) :
    ((tailHandler source remaining realRequest imaginaryRequest question).run
      (pathReply (source :: remaining) realRequest imaginaryRequest)).value =
      .ok (pathReply remaining (half realRequest) (half imaginaryRequest) question) := rfl

/-- Matching raw replies preserve the complete checked reply execution. -/
private theorem checkedQuery_run {OuterQuestion OuterReply InnerQuestion InnerReply Transport Error : Type}
    {Question Answer Value Invalid : Type}
    (recorded : Question →
      CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport (Except Error Answer))
    (direct : Question → Protocol InnerQuestion InnerReply (Except Error Answer))
    (question : Question) (check : Answer → Except Invalid Value) (embed : Invalid → Error)
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (agrees : ∀ question, ((recorded question).run outer).value = .ok ((direct question).run inner)) :
    (((checkedQuery recorded question check embed).run).run outer).value =
      .ok (((checkedQuery direct question check embed).run).run inner) := by
  unfold checkedQuery
  dsimp only [ExceptT.mk, ExceptT.run, Functor.map]
  exact CheckedRecording.map_run_agreement _ _ _ outer inner (agrees question)

/-- Matching replies preserve the whole real-path execution, including semantic failures. -/
private theorem realWithQuery_run {OuterQuestion OuterReply InnerQuestion InnerReply Transport Error : Type}
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply) :
    ∀ (source : Source.PolynomialPath) (state : RealState source) (realRequest imaginaryRequest : AccuracyRequest)
      (embed : Failure source realRequest imaginaryRequest → Error)
      (recorded : Query source realRequest imaginaryRequest →
        CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport (Except Error (Reply source)))
      (direct : Query source realRequest imaginaryRequest →
        Protocol InnerQuestion InnerReply (Except Error (Reply source)))
      (_agrees : ∀ question, ((recorded question).run outer).value = .ok ((direct question).run inner)),
      ((realWithQuery source state realRequest imaginaryRequest embed recorded).run outer).value =
        .ok ((realWithQuery source state realRequest imaginaryRequest embed direct).run inner)
  | [], _, _, _, _, _, _, _ => rfl
  | source :: remaining, state, realRequest, imaginaryRequest, embed, recorded, direct, agrees => by
      change Partition.Continuous.Observation.RealState source × RealState remaining at state
      simp only [realWithQuery, Bind.bind, Pure.pure, Functor.map]
      apply CheckedRecording.bind_run_agreement
      · apply Continuation.historyWithQuery_except_run
        intro question
        exact checkedQuery_run recorded direct (.inl (.inl question))
          (checkRealPoint source remaining realRequest imaginaryRequest question) embed outer inner agrees
      · cases value : (((Continuation.historyWithQuery (realModulus source) state.1 (half realRequest)
          (fun question => checkedQuery direct (.inl (.inl question))
            (checkRealPoint source remaining realRequest imaginaryRequest question) embed)).run).run inner).value with
        | error invalid => rfl
        | ok returned =>
          cases returned with
          | error invalid => rfl
          | ok nextHead =>
            apply CheckedRecording.map_run_agreement
            apply realWithQuery_run outer inner remaining state.2 (half realRequest) (half imaginaryRequest)
            intro question
            exact checkedQuery_run recorded direct (.inr question)
              (checkTailReply source remaining realRequest imaginaryRequest question) embed outer inner agrees

/-- Matching replies preserve the whole imaginary-path execution, including semantic failures. -/
private theorem imaginaryWithQuery_run {OuterQuestion OuterReply InnerQuestion InnerReply Transport Error : Type}
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply) :
    ∀ (source : Source.PolynomialPath) (state : ImaginaryState source) (realRequest imaginaryRequest : AccuracyRequest)
      (embed : Failure source realRequest imaginaryRequest → Error)
      (recorded : Query source realRequest imaginaryRequest →
        CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport (Except Error (Reply source)))
      (direct : Query source realRequest imaginaryRequest →
        Protocol InnerQuestion InnerReply (Except Error (Reply source)))
      (_agrees : ∀ question, ((recorded question).run outer).value = .ok ((direct question).run inner)),
      ((imaginaryWithQuery source state realRequest imaginaryRequest embed recorded).run outer).value =
        .ok ((imaginaryWithQuery source state realRequest imaginaryRequest embed direct).run inner)
  | [], _, _, _, _, _, _, _ => rfl
  | source :: remaining, state, realRequest, imaginaryRequest, embed, recorded, direct, agrees => by
      change Partition.Continuous.Observation.ImaginaryState source × ImaginaryState remaining at state
      simp only [imaginaryWithQuery, Bind.bind, Pure.pure, Functor.map]
      apply CheckedRecording.bind_run_agreement
      · apply Continuation.historyWithQuery_except_run
        intro question
        exact checkedQuery_run recorded direct (.inl (.inr question))
          (checkImaginaryPoint source remaining realRequest imaginaryRequest question) embed outer inner agrees
      · cases value : (((Continuation.historyWithQuery (imaginaryModulus source) state.1 (half imaginaryRequest)
          (fun question => checkedQuery direct (.inl (.inr question))
            (checkImaginaryPoint source remaining realRequest imaginaryRequest question) embed)).run).run
            inner).value with
        | error invalid => rfl
        | ok returned =>
          cases returned with
          | error invalid => rfl
          | ok nextHead =>
            apply CheckedRecording.map_run_agreement
            apply imaginaryWithQuery_run outer inner remaining state.2 (half realRequest) (half imaginaryRequest)
            intro question
            exact checkedQuery_run recorded direct (.inr question)
              (checkTailReply source remaining realRequest imaginaryRequest question) embed outer inner agrees

/-- Matching forwarding retains the complete original path result and ordered exchanges. -/
theorem computationRecordedWith_run {OuterQuestion OuterReply Transport : Type}
    (source : Source.PolynomialPath) (real : RealState source) (imaginary : ImaginaryState source)
    (realRequest imaginaryRequest : AccuracyRequest)
    (forward : Query source realRequest imaginaryRequest →
      Protocol OuterQuestion OuterReply (Except Transport (Reply source)))
    (outer : OuterQuestion → OuterReply) (inner : Query source realRequest imaginaryRequest → Reply source)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((computationRecordedWith source real imaginary realRequest imaginaryRequest forward).run outer).value =
      .ok ((computation source real imaginary realRequest imaginaryRequest).run inner) := by
  let ok : Reply source → Except (Failure source realRequest imaginaryRequest) (Reply source) := Except.ok
  have raw : ∀ question,
      ((CheckedRecording.map ok (CheckedRecording.query forward question)).run outer).value =
        .ok (((Protocol.query question).map ok).run inner) := by
    intro question
    apply CheckedRecording.map_run_agreement
    rw [CheckedRecording.query_run_value, agrees]
    rfl
  unfold computationRecordedWith computation computationWithQuery
  simp only [Bind.bind, Pure.pure, Functor.map]
  apply CheckedRecording.bind_run_agreement
  · exact realWithQuery_run outer inner source real realRequest imaginaryRequest id _ _ raw
  · cases value : ((realWithQuery source real realRequest imaginaryRequest id
        (fun question => (Protocol.query question).map ok)).run inner).value with
    | error invalid => rfl
    | ok nextReal =>
      apply CheckedRecording.map_run_agreement
      exact imaginaryWithQuery_run outer inner source imaginary realRequest imaginaryRequest id _ _ raw

/-- Original raw replies pass the combined occurrence and coordinate check. -/
private theorem checkedQuery_original {OuterQuestion OuterReply Error : Type}
    {source : Source.PolynomialPath} {realRequest imaginaryRequest : AccuracyRequest}
    (query : Query source realRequest imaginaryRequest →
      Protocol OuterQuestion OuterReply (Except Error (Reply source)))
    (outer : OuterQuestion → OuterReply)
    (agrees : ∀ question, ((query question).run outer).value =
      .ok (pathReply source realRequest imaginaryRequest question))
    {Value Invalid : Type} (question : Query source realRequest imaginaryRequest)
    (check : Reply source → Except Invalid Value) (embed : Invalid → Error) (value : Value)
    (correct : check (pathReply source realRequest imaginaryRequest question) = .ok value) :
    (((checkedQuery query question check embed).run).run outer).value = .ok value := by
  unfold checkedQuery
  dsimp only [ExceptT.mk, ExceptT.run, Functor.map]
  rw [Protocol.map_run_value, agrees]
  dsimp only [Except.bind]
  rw [correct]
  rfl

/-- Original raw replies return the original continued real path from the same saved histories. -/
private theorem realWithQuery_original {OuterQuestion OuterReply Error : Type} (outer : OuterQuestion → OuterReply) :
    ∀ (source : Source.PolynomialPath) (state : RealState source) (realRequest imaginaryRequest : AccuracyRequest)
      (embed : Failure source realRequest imaginaryRequest → Error)
      (query : Query source realRequest imaginaryRequest →
      Protocol OuterQuestion OuterReply (Except Error (Reply source)))
      (_agrees : ∀ question, ((query question).run outer).value =
      .ok (pathReply source realRequest imaginaryRequest question)),
      ((realWithQuery source state realRequest imaginaryRequest embed query).run outer).value =
        .ok ((boundProcess source).request state realRequest.tolerance realRequest.positive)
  | [], state, _, _, _, _, _ => by cases state; rfl
  | source :: remaining, state, realRequest, imaginaryRequest, embed, query, agrees => by
      change (producer (realModulus source)).integrationProcess.State × RealState remaining at state
      have headValue := Continuation.historyWithQuery_except_value (realModulus source) state.1 (half realRequest)
        (fun question => checkedQuery query (.inl (.inl question))
          (checkRealPoint source remaining realRequest imaginaryRequest question) embed) outer
        (Continuation.originalReplyAll (Preparation.prepare (realModulus source) (half realRequest)))
        (fun question => checkedQuery_original query outer agrees (.inl (.inl question))
          (checkRealPoint source remaining realRequest imaginaryRequest question) embed _ rfl)
      have innerValue := Continuation.historyComputation_original (realModulus source) state.1 (half realRequest)
      simp only [realWithQuery, Bind.bind, Pure.pure, Functor.map]
      rw [Protocol.bind_run_value, headValue]
      rw [innerValue]
      rw [Protocol.map_run_value]
      rw [realWithQuery_original outer remaining state.2 (half realRequest) (half imaginaryRequest)
        (fun invalid => embed (.tail invalid)) _ (fun question =>
          checkedQuery_original query outer agrees (.inr question)
            (checkTailReply source remaining realRequest imaginaryRequest question) embed _ rfl)]
      rfl

/-- Original raw replies return the original continued imaginary path from the same saved histories. -/
private theorem imaginaryWithQuery_original {OuterQuestion OuterReply Error : Type}
    (outer : OuterQuestion → OuterReply) :
    ∀ (source : Source.PolynomialPath) (state : ImaginaryState source) (realRequest imaginaryRequest : AccuracyRequest)
      (embed : Failure source realRequest imaginaryRequest → Error)
      (query : Query source realRequest imaginaryRequest →
      Protocol OuterQuestion OuterReply (Except Error (Reply source)))
      (_agrees : ∀ question, ((query question).run outer).value =
      .ok (pathReply source realRequest imaginaryRequest question)),
      ((imaginaryWithQuery source state realRequest imaginaryRequest embed query).run outer).value =
        .ok ((imaginaryBoundProcess source).request state imaginaryRequest.tolerance imaginaryRequest.positive)
  | [], state, _, _, _, _, _ => by cases state; rfl
  | source :: remaining, state, realRequest, imaginaryRequest, embed, query, agrees => by
      change (producer (imaginaryModulus source)).integrationProcess.State × ImaginaryState remaining at state
      have headValue := Continuation.historyWithQuery_except_value (imaginaryModulus source)
        state.1 (half imaginaryRequest)
        (fun question => checkedQuery query (.inl (.inr question))
          (checkImaginaryPoint source remaining realRequest imaginaryRequest question) embed) outer
        (Continuation.originalReplyAll (Preparation.prepare (imaginaryModulus source) (half imaginaryRequest)))
        (fun question => checkedQuery_original query outer agrees (.inl (.inr question))
          (checkImaginaryPoint source remaining realRequest imaginaryRequest question) embed _ rfl)
      have innerValue := Continuation.historyComputation_original (imaginaryModulus source)
        state.1 (half imaginaryRequest)
      simp only [imaginaryWithQuery, Bind.bind, Pure.pure, Functor.map]
      rw [Protocol.bind_run_value, headValue]
      rw [innerValue]
      rw [Protocol.map_run_value]
      rw [imaginaryWithQuery_original outer remaining state.2 (half realRequest) (half imaginaryRequest)
        (fun invalid => embed (.tail invalid)) _ (fun question =>
          checkedQuery_original query outer agrees (.inr question)
            (checkTailReply source remaining realRequest imaginaryRequest question) embed _ rfl)]
      rfl

/-- Original real-source execution produces the original ordered path request. -/
theorem realComputation_original (source : Source.PolynomialPath) (state : RealState source)
    (realRequest imaginaryRequest : AccuracyRequest) :
    ((realComputation source state realRequest imaginaryRequest).run
      (pathReply source realRequest imaginaryRequest)).value =
      .ok ((boundProcess source).request state realRequest.tolerance realRequest.positive) :=
  realWithQuery_original (pathReply source realRequest imaginaryRequest) source state
    realRequest imaginaryRequest id (fun question => (Protocol.query question).map Except.ok) (fun _ => rfl)

/-- Original imaginary-source execution produces the original ordered path request. -/
theorem imaginaryComputation_original (source : Source.PolynomialPath) (state : ImaginaryState source)
    (realRequest imaginaryRequest : AccuracyRequest) :
    ((imaginaryComputation source state realRequest imaginaryRequest).run
      (pathReply source realRequest imaginaryRequest)).value =
      .ok ((imaginaryBoundProcess source).request state imaginaryRequest.tolerance imaginaryRequest.positive) :=
  imaginaryWithQuery_original (pathReply source realRequest imaginaryRequest) source state
    realRequest imaginaryRequest id (fun question => (Protocol.query question).map Except.ok) (fun _ => rfl)

/-- Original execution returns both original ordered path requests and their complete outer trace. -/
theorem computation_original (source : Source.PolynomialPath) (real : RealState source)
    (imaginary : ImaginaryState source) (realRequest imaginaryRequest : AccuracyRequest) :
    ((computation source real imaginary realRequest imaginaryRequest).run
      (pathReply source realRequest imaginaryRequest)).value =
      .ok ((boundProcess source).request real realRequest.tolerance realRequest.positive,
        (imaginaryBoundProcess source).request imaginary imaginaryRequest.tolerance imaginaryRequest.positive) := by
  unfold computation computationWithQuery
  simp only [Bind.bind, Pure.pure, Functor.map]
  rw [Protocol.bind_run_value, realWithQuery_original (pathReply source realRequest imaginaryRequest) source real
    realRequest imaginaryRequest id (fun question => (Protocol.query question).map Except.ok) (fun _ => rfl)]
  rw [Protocol.map_run_value, imaginaryWithQuery_original (pathReply source realRequest imaginaryRequest)
    source imaginary
    realRequest imaginaryRequest id (fun question => (Protocol.query question).map Except.ok) (fun _ => rfl)]
  rfl

/-- Replay returns both original continued path states using only the recorded source replies. -/
theorem computation_replay (source : Source.PolynomialPath) (real : RealState source)
    (imaginary : ImaginaryState source) (realRequest imaginaryRequest : AccuracyRequest) :
    let program := computation source real imaginary realRequest imaginaryRequest
    let oracle := pathReply source realRequest imaginaryRequest
    program.replayExact (program.run oracle).trace =
      .ok (.ok ((boundProcess source).request real realRequest.tolerance realRequest.positive,
        (imaginaryBoundProcess source).request imaginary imaginaryRequest.tolerance imaginaryRequest.positive)) := by
  let program := computation source real imaginary realRequest imaginaryRequest
  let oracle := pathReply source realRequest imaginaryRequest
  change program.replayExact (program.run oracle).trace = _
  rw [program.replayExact_run, computation_original]

/-- Changing replies outside the observed path trace preserves the complete original execution. -/
theorem payload_erasure (source : Source.PolynomialPath) (real : RealState source)
    (imaginary : ImaginaryState source) (realRequest imaginaryRequest : AccuracyRequest)
    {Payload : Type} (payload : Payload)
    (outside : Payload → Query source realRequest imaginaryRequest → Reply source) :
    let program := computation source real imaginary realRequest imaginaryRequest
    let oracle := pathReply source realRequest imaginaryRequest
    program.run (Boundary.Trace.overlay (program.run oracle).trace (outside payload)) = program.run oracle :=
  (computation source real imaginary realRequest imaginaryRequest).annotation_erasure
    (pathReply source realRequest imaginaryRequest) payload outside

/-- Both returned path enclosures contain the same retained original compiled sample.

The compilation is supplied by its original source owner, and both coordinate
states are the actual results of the ordered source requests. -/
theorem compiled_coordinates_contained {source : Source.PolynomialPath}
    (compiled : Compiled.CompiledPartition source) (real : RealState source) (imaginary : ImaginaryState source)
    (realRequest imaginaryRequest : AccuracyRequest) :
    let realState := (boundProcess source).request real realRequest.tolerance realRequest.positive
    let imaginaryState := (imaginaryBoundProcess source).request imaginary imaginaryRequest.tolerance
      imaginaryRequest.positive
    ((boundProcess source).bound realState).Contains compiled.sample.re ∧
      ((imaginaryBoundProcess source).bound imaginaryState).Contains compiled.sample.im := by
  rw [compiled.sample_eq]
  exact sample_coordinates_contained compiled.cells _ _

/-- The returned path midpoints have a squared-error bound for that retained compiled sample. -/
theorem compiled_midpoint_normSq_le {source : Source.PolynomialPath}
    (compiled : Compiled.CompiledPartition source) (real : RealState source) (imaginary : ImaginaryState source)
    (realRequest imaginaryRequest : AccuracyRequest) :
    let realState := (boundProcess source).request real realRequest.tolerance realRequest.positive
    let imaginaryState := (imaginaryBoundProcess source).request imaginary imaginaryRequest.tolerance
      imaginaryRequest.positive
    Norm.Basic.normSq (compiled.sample - midpoint source realState imaginaryState) ≤
      (((boundProcess source).bound realState).width * (1 / 2)) ^ 2 +
      (((imaginaryBoundProcess source).bound imaginaryState).width * (1 / 2)) ^ 2 := by
  rw [compiled.sample_eq]
  exact sample_midpoint_normSq_le compiled.cells _ _

end Purelib.Integration.Polynomial.Gaussian.Partition.Cells.Continuous.Observation

end
