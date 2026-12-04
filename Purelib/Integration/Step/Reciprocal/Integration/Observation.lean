module
public import Purelib.Integration.Step.Reciprocal.Integration
public import Purelib.Integration.Cell.Source.Exceptional.Observation
public import Purelib.Integration.Cell.Source.Initial.Observation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing reciprocal-step integration

The original positive request fixes its finite reciprocal cutoff, exceptional
preparation and target source. The displayed ordered calls include the actual
truncated-source observations and the original-source reads on the marked
initial tail. Returned points construct the same complete reciprocal result.
-/

public section

namespace Purelib.Integration.Step.Reciprocal.Observation

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration
open Purelib.Integration.SourceFrontier

/-- The selected exceptional preparation of the original finite reciprocal truncation. -/
@[expose] def preparation (request : AccuracyRequest) :=
  SourceFrontier.Exceptional.Preparation.prepare (auxiliaryModulus request) (quarterRequest request)

/-- An original truncated-mesh occurrence or a target-source rational tail tag. -/
abbrev Query (request : AccuracyRequest) :=
  Sum (SourceFrontier.Observation.Entry (preparation request).partition) Fraction.Rational

/-- A reply retains whether it came from the truncated or original reciprocal source. -/
abbrev Reply (request : AccuracyRequest) :=
  Sum (SourcePoint (truncated (tailCount request.tolerance))) (SourcePoint value)

set_option genInjectivity false in
/-- An invalid reciprocal reply at an original request and its selected source partition.

The partition is retained as a parameter so constructor metadata need not
reduce the request's complete preparation. Every failure retains its actual
request or invalid-tag witness. -/
inductive ReplyFailure (request : AccuracyRequest) (partition : Partition.Unit.Normalized) where
  /-- The reply belongs to the other original source operation. -/ | operation
      (requested : Sum (SourceFrontier.Observation.Entry partition) Fraction.Rational)
  /-- A truncated-source reply has the wrong original mesh tag. -/ | auxiliary
      (invalid : SourceFrontier.Observation.InvalidTag partition)
  /-- A target-source reply has the wrong marked-tail tag. -/ | tail
      (invalid : Initial.Observation.InvalidTag)

constructive_injectivity ReplyFailure

/-- A reciprocal failure at the exact partition selected by its original request. -/
abbrev Failure (request : AccuracyRequest) := ReplyFailure request (preparation request).partition

/-- The original two source owners answer their own displayed requests. -/
@[expose] def originalReply (request : AccuracyRequest) : Query request → Reply request :=
  let count := tailCount request.tolerance
  let source := truncated count
  fun
  | .inl entry => .inl (SourceFrontier.Observation.originalReply source (preparation request).partition entry)
  | .inr point => .inr (Initial.Observation.originalReply value point)

/-- Forward one truncated-source request, retaining transport and wrong-operation failures. -/
@[expose] def auxiliaryHandlerWith {OuterQuery OuterReply Error : Type} (request : AccuracyRequest)
    (forward : Query request → Protocol OuterQuery OuterReply (Except Error (Reply request)))
    (failure : Failure request → Error)
    (entry : SourceFrontier.Observation.Entry (preparation request).partition) :
    Protocol OuterQuery OuterReply (Except Error (SourcePoint (truncated (tailCount request.tolerance)))) :=
  (forward (.inl entry)).map fun result => match result with
    | .error invalid => .error invalid
    | .ok (.inl point) => .ok point
    | .ok (.inr _) => .error (failure (.operation (.inl entry)))

/-- Compose the exceptional truncation through the actual checked source operation. -/
@[expose] def auxiliaryProgramWith {OuterQuery OuterReply Error : Type}
    (cached : List (SourcePoint value)) (request : AccuracyRequest)
    (forward : Query request → Protocol OuterQuery OuterReply (Except Error (Reply request)))
    (failure : Failure request → Error) :=
  Exceptional.Observation.computationRecordedWith (auxiliaryModulus request)
    (auxiliaryCachedReadings request cached) (quarterRequest request)
    (auxiliaryHandlerWith request forward failure)

/-- Matching checked requests retain the complete original auxiliary execution. -/
theorem auxiliaryProgramWith_original {OuterQuery OuterReply Error : Type}
    (cached : List (SourcePoint value)) (request : AccuracyRequest)
    (forward : Query request → Protocol OuterQuery OuterReply (Except Error (Reply request)))
    (failure : Failure request → Error) (outer : OuterQuery → OuterReply)
    (same : ∀ question, ((forward question).run outer).value = .ok (originalReply request question)) :
    ((auxiliaryProgramWith cached request forward failure).run outer).value =
      .ok ((Exceptional.Observation.computation (auxiliaryModulus request)
        (auxiliaryCachedReadings request cached) (quarterRequest request)).run
          (SourceFrontier.Observation.originalReply (truncated (tailCount request.tolerance))
            (preparation request).partition)) := by
  unfold auxiliaryProgramWith
  apply Exceptional.Observation.computationRecordedWith_agreement
  intro entry
  unfold auxiliaryHandlerWith
  rw [Protocol.map_run_value, same]
  rfl

/-- Forward one marked-tail request, retaining transport and wrong-operation failures. -/
@[expose] def tailHandlerWith {OuterQuery OuterReply Error : Type} (request : AccuracyRequest)
    (forward : Query request → Protocol OuterQuery OuterReply (Except Error (Reply request)))
    (failure : Failure request → Error) (point : Fraction.Rational) :
    Protocol OuterQuery OuterReply (Except Error (SourcePoint value)) :=
  (forward (.inr point)).map fun result => match result with
    | .error invalid => .error invalid
    | .ok (.inl _) => .error (failure (.operation (.inr point)))
    | .ok (.inr point) => .ok point

/-- The original target source lies in its retained unit range. -/
theorem bounded (point : Fraction.Rational) (_lower : 0 ≤ point) (_upper : point ≤ 1) :
    unitRange.Contains (value point) := unitRange_contains point

/-- Assemble the original reciprocal result from returned truncated and target-source frontiers. -/
@[expose] def assemble (cached : List (SourcePoint value)) (request : AccuracyRequest)
    (auxiliary : Exceptional.Observation.CertifiedResult (auxiliaryModulus request)
      (auxiliaryCachedReadings request cached) (quarterRequest request))
    (frontier : Initial.Observation.CertifiedFrontier cached auxiliary.val.frontier
      (1 / (tailCount request.tolerance : Fraction.Rational)) unitRange (agreement request) bounded) : Result := by
  have auxiliary_eq : auxiliary.val = auxiliaryResult request := auxiliary.property.trans
    (SourceFrontier.Exceptional.buildCached_eq (auxiliaryModulus request)
      (auxiliaryCachedReadings request cached) (quarterRequest request))
  have frontier_eq : frontier.val = SourceFrontier.Initial.replace auxiliary.val.frontier
      (1 / (tailCount request.tolerance : Fraction.Rational)) unitRange (agreement request) bounded :=
    frontier.property.trans (SourceFrontier.Initial.replaceCached_eq cached auxiliary.val.frontier
      (1 / (tailCount request.tolerance : Fraction.Rational)) unitRange (agreement request) bounded)
  have accurate : (integralBound frontier.val.cells).width < request.tolerance := by
    rw [frontier_eq, auxiliary_eq]
    exact frontier_width_lt request
  exact ⟨request, auxiliary.val, auxiliary_eq, frontier.val, frontier_eq, accurate⟩

/-- Returned source frontiers assemble into the exact original cache-aware reciprocal result. -/
theorem assemble_eq (cached : List (SourcePoint value)) (request : AccuracyRequest)
    (auxiliary : Exceptional.Observation.CertifiedResult (auxiliaryModulus request)
      (auxiliaryCachedReadings request cached) (quarterRequest request))
    (frontier : Initial.Observation.CertifiedFrontier cached auxiliary.val.frontier
      (1 / (tailCount request.tolerance : Fraction.Rational)) unitRange (agreement request) bounded) :
    assemble cached request auxiliary frontier = buildCached cached request := by
  cases auxiliary with
  | mk auxiliary auxiliary_eq =>
    cases auxiliary_eq
    cases frontier with
    | mk frontier frontier_eq =>
      cases frontier_eq
      rfl

/-- A complete reciprocal result certified as the original cache-aware construction. -/
abbrev CertifiedResult (cached : List (SourcePoint value)) (request : AccuracyRequest) :=
  {result : Result // result = buildCached cached request}

/-- The complete auxiliary observation execution for an original reciprocal request. -/
abbrev AuxiliaryExecution (cached : List (SourcePoint value)) (request : AccuracyRequest) :=
  Basic.Execution (SourceFrontier.Observation.Entry (preparation request).partition)
    (SourcePoint (truncated (tailCount request.tolerance)))
    (Except (SourceFrontier.Observation.InvalidTag (preparation request).partition)
      (Exceptional.Observation.CertifiedResult (auxiliaryModulus request)
        (auxiliaryCachedReadings request cached) (quarterRequest request)))

/-- Finish an auxiliary execution using its retained original tail endpoint.

The endpoint equality identifies the supplied value with the request's
selected tail. Checked forwarding acquires the actual target readings and
retains operation, auxiliary-tag and tail-tag failures separately. -/
@[expose] def finishWith {OuterQuery OuterReply Error : Type}
    (cached : List (SourcePoint value)) (request : AccuracyRequest)
    (endpoint : Fraction.Rational) (endpointEq : endpoint = 1 / (tailCount request.tolerance : Fraction.Rational))
    (forward : Query request → Protocol OuterQuery OuterReply (Except Error (Reply request)))
    (failure : Failure request → Error) (result : Except Error (AuxiliaryExecution cached request)) :
    Protocol OuterQuery OuterReply (Except Error (CertifiedResult cached request)) :=
  match result with
  | .error invalid => .pure (.error invalid)
  | .ok execution =>
      match execution.value with
      | .error invalid => .pure (.error (failure (.auxiliary invalid)))
      | .ok auxiliary =>
          let sameTail : ∀ point, endpoint < point → value point = truncated (tailCount request.tolerance) point :=
            fun point above => agreement request point (endpointEq ▸ above)
          Protocol.map (fun result =>
              match result with
              | .error invalid => .error invalid
              | .ok execution =>
                  match execution.value with
                  | .error invalid => .error (failure (.tail invalid))
                  | .ok frontier =>
                      have sameFrontier : Initial.Observation.CertifiedFrontier cached auxiliary.val.frontier
                          endpoint unitRange sameTail bounded =
                          Initial.Observation.CertifiedFrontier cached auxiliary.val.frontier
                            (1 / (tailCount request.tolerance : Fraction.Rational)) unitRange
                            (agreement request) bounded := by
                        cases endpointEq
                        rfl
                      let original := cast sameFrontier frontier
                      .ok ⟨assemble cached request auxiliary original,
                        assemble_eq cached request auxiliary original⟩)
            (Initial.Observation.computationRecordedWith cached auxiliary.val.frontier endpoint unitRange sameTail
              bounded (tailHandlerWith request forward failure))

/-- Observe both original reciprocal source stages through the supplied checked operation.

Both direct execution and outer source compositions use this same auxiliary
then marked-tail construction. The first transport or mathematical reply error
stops the procedure before any later source request. -/
@[expose] def computationWith {OuterQuery OuterReply Error : Type}
    (cached : List (SourcePoint value)) (request : AccuracyRequest)
    (forward : Query request → Protocol OuterQuery OuterReply (Except Error (Reply request)))
    (failure : Failure request → Error) :
    Protocol OuterQuery OuterReply (Except Error (CertifiedResult cached request)) :=
  let endpoint := 1 / (tailCount request.tolerance : Fraction.Rational)
  Protocol.bind (auxiliaryProgramWith cached request forward failure)
    (finishWith cached request endpoint rfl forward failure)

/-- Matching checked source replies return the complete original certified reciprocal result. -/
theorem computationWith_original {OuterQuery OuterReply Error : Type}
    (cached : List (SourcePoint value)) (request : AccuracyRequest)
    (forward : Query request → Protocol OuterQuery OuterReply (Except Error (Reply request)))
    (failure : Failure request → Error) (outer : OuterQuery → OuterReply)
    (same : ∀ question, ((forward question).run outer).value = .ok (originalReply request question)) :
    ((computationWith cached request forward failure).run outer).value =
      .ok ⟨buildCached cached request, rfl⟩ := by
  unfold computationWith
  dsimp only
  erw [Protocol.bind_run_value, auxiliaryProgramWith_original cached request forward failure outer same]
  unfold finishWith
  dsimp only [preparation]
  rw [Exceptional.Observation.computation_original]
  have tailOriginal (auxiliary : SourceFrontier.Exceptional.Result (auxiliaryModulus request)) :=
    Initial.Observation.computationRecordedWith_run cached auxiliary.frontier
      (1 / (tailCount request.tolerance : Fraction.Rational)) unitRange (agreement request) bounded
      (tailHandlerWith request forward failure) outer (Initial.Observation.originalReply value)
      (fun point => by
        unfold tailHandlerWith
        rw [Protocol.map_run_value, same]
        rfl)
  rw [Protocol.map_run_value, tailOriginal]
  dsimp only
  rw [Initial.Observation.computation_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact assemble_eq cached request _ _

/-- Observe the original finite truncation and marked-tail source replacement in their actual order. -/
@[expose] def computation (cached : List (SourcePoint value)) (request : AccuracyRequest) :
    Protocol (Query request) (Reply request) (Except (Failure request) (CertifiedResult cached request)) :=
  computationWith cached request (fun question => (Protocol.query question).map Except.ok) id

/-- Original-source execution returns the complete cache-aware reciprocal result. -/
theorem computation_original (cached : List (SourcePoint value)) (request : AccuracyRequest) :
    ((computation cached request).run (originalReply request)).value =
      .ok ⟨buildCached cached request, rfl⟩ := by
  unfold computation
  apply computationWith_original
  intro question
  rfl

/-- Exact replay recovers the complete reciprocal result without repeating either displayed source request. -/
theorem computation_replay (cached : List (SourcePoint value)) (request : AccuracyRequest) :
    (computation cached request).replayExact
      ((computation cached request).run (originalReply request)).trace =
        .ok (.ok ⟨buildCached cached request, rfl⟩) := by
  rw [(computation cached request).replayExact_run, computation_original]

/-- Replies outside the executed reciprocal-source trace preserve the complete result and ordered trace. -/
theorem payload_erasure (cached : List (SourcePoint value)) (request : AccuracyRequest)
    {Payload : Type} (payload : Payload) (outside : Payload → Query request → Reply request) :
    (computation cached request).run (Boundary.Trace.overlay
      ((computation cached request).run (originalReply request)).trace (outside payload)) =
      (computation cached request).run (originalReply request) :=
  (computation cached request).annotation_erasure (originalReply request) payload outside

end Purelib.Integration.Step.Reciprocal.Observation

end
