module
public import Purelib.Integration.Cell.Numerical.Continuous.Observation
public import Purelib.Integration.Cell.Numerical.Continuous.Producer
public import Purelib.Integration.Cell.Numerical.Common.Observation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing persistent numerical-source requests

The original numerical modulus and retained finite history are fixed inputs.
The fresh mesh and common refinement display their actual point requests.
Common requests carry their actual saved bank so the same returned point state
supplies both indexed parents without reconstructing the fresh producer.
-/

public section

namespace Purelib.Integration.NumericalFrontier.Continuous.Observation.Continuation

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat

universe u v w x

/-- A fresh-mesh occurrence or a common-child request with its actual point bank. -/
abbrev Query {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) :=
  Sum (Entry prepared) (List (NumericalPoint source) × Common.Observation.Query)

/-- A fresh point reply or a common point reply retaining its actual original bank. -/
abbrev Reply {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (request : AccuracyRequest) :=
  Sum (CachedReply prepared cached)
    (Sigma fun bank : List (NumericalPoint source) => Common.Observation.Reply bank request)

set_option genInjectivity false in
/-- A wrong reply or invalid point occurrence at the numerical continuation boundary. -/
inductive Failure {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) where
  /-- A reply belongs to the other displayed request operation. -/ | operation (requested : Query prepared)
  /-- A common reply carries a point bank other than the actual original bank. -/ | bank
      (requested reported : List (NumericalPoint source)) (different : reported ≠ requested)
  /-- A fresh point reply names the wrong original mesh occurrence. -/ | fresh (invalid : InvalidEntry prepared)
  /-- A common point reply names the wrong original common child. -/ | common (invalid : Common.Observation.Invalid)

constructive_injectivity Failure

/-- The exact bank consumed by the original common refinement after a fresh request. -/
@[expose] def available {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (previous : NumericalFrontier source) (cached : List (NumericalPoint source)) (fresh : CachedResult modulus) :
    List (NumericalPoint source) :=
  fresh.frontier.cells.map (fun cell => cell.item) ++ previous.cells.map (fun cell => cell.item) ++ cached

/-- Original source replies use the supplied fresh occurrence or actual common point bank. -/
@[expose] def originalReplyAll {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    Query prepared → Reply prepared cached request
  | .inl entry => .inl (originalCachedReply prepared cached entry)
  | .inr (bank, query) => .inr ⟨bank, Common.Observation.originalReply bank request query⟩

/-- Validate a raw fresh reply after its displayed tagged exchange has been recorded. -/
@[expose] def checkFresh {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (entry : Entry prepared) (reply : Reply prepared cached request) :
    Except (Failure prepared) (CachedPoint prepared cached entry) :=
  match reply with
  | .inl point => (checkCachedReply prepared cached entry point).mapError Failure.fresh
  | .inr _ => .error (.operation (.inl entry))

/-- Validate the actual bank of a common reply, retaining its original returned point. -/
@[expose] def checkCommon {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (bank : List (NumericalPoint source)) (question : Common.Observation.Query)
    (reply : Reply prepared cached request) :
    Except (Failure prepared) (Common.Observation.Reply bank request) :=
  match reply with
  | .inl _ => .error (.operation (.inr (bank, question)))
  | .inr ⟨reported, point⟩ =>
      if same : reported = bank then .ok (same ▸ point)
      else .error (.bank bank reported same)

/-- Display one bank-bearing common request and check the actual raw reply. -/
@[expose] def commonHandler {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (bank : List (NumericalPoint source)) (question : Common.Observation.Query) :
    Protocol (Query prepared) (Reply prepared cached request)
      (Except (Failure prepared) (Common.Observation.Reply bank request)) :=
  (Protocol.query (.inr (bank, question))).map (checkCommon prepared cached request bank question)

/-- Reuse a fresh point or execute and then decode its raw tagged request. -/
@[expose] def freshPointWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (query : Query prepared → M (Reply prepared cached request)) (entry : Entry prepared) :
    M (Except (Failure prepared) (CachedPoint prepared cached entry)) :=
  match NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest with
  | some _ => pure (.ok ⟨(prepared.cachedStart cached entry).val, rfl⟩)
  | none => checkFresh prepared cached request entry <$> query (.inl entry)

/-- Reuse a common point or execute its tagged request before validating bank and interval. -/
@[expose] def commonPointWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (query : Query prepared → M (Reply prepared cached request))
    (bank : List (NumericalPoint source)) (question : Common.Observation.Query) :
    M (Except (Failure prepared) (Common.Observation.Selected bank request question)) :=
  match NumericalPoint.findSufficient bank question.val.start request with
  | some _ => pure (.ok (Common.Observation.originalReply bank request question).point)
  | none => (fun reply => (checkCommon prepared cached request bank question reply).bind fun point =>
      (Common.Observation.checkReply bank request question point).mapError Failure.common) <$>
        query (.inr (bank, question))

/-- Assemble a fresh result through the shared finite cell traversal and actual tagged queries. -/
@[expose] def freshWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → BoundProcess} (modulus : Rational.Uniform.Numerical source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    (query : Query prepared → M (Reply prepared cached request)) :
    M (Except (Failure prepared) (CertifiedResult modulus cached request)) :=
  (fun returned => returned.map fun cells =>
    (⟨resultFromCells prepared cached cells, by
      cases same
      exact resultFromCells_eq modulus cached request cells⟩ : CertifiedResult modulus cached request)) <$>
        cellsWithPoint prepared cached (freshPointWithQuery prepared cached request query)
          prepared.partition.intervals.attach

/-- Matching raw exchanges preserve the entire fresh-point execution, including invalid replies. -/
theorem freshPointWithQuery_run {OuterQuestion : Type v} {OuterReply : Type w} {Transport : Type x}
    {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (recorded : Query prepared → CheckedRecording OuterQuestion OuterReply
      (Query prepared) (Reply prepared cached request) Transport (Reply prepared cached request))
    (direct : Query prepared →
      Protocol (Query prepared) (Reply prepared cached request) (Reply prepared cached request))
    (outer : OuterQuestion → OuterReply) (inner : Query prepared → Reply prepared cached request)
    (agrees : ∀ question, ((recorded question).run outer).value = .ok ((direct question).run inner))
    (entry : Entry prepared) :
    ((freshPointWithQuery prepared cached request recorded entry).run outer).value =
      .ok ((freshPointWithQuery prepared cached request direct entry).run inner) := by
  unfold freshPointWithQuery
  cases NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest with
  | some retained => rfl
  | none => exact CheckedRecording.map_run_agreement _ _ _ outer inner (agrees _)

/-- Matching raw exchanges preserve the common-point execution before and after bank validation. -/
theorem commonPointWithQuery_run {OuterQuestion : Type v} {OuterReply : Type w} {Transport : Type x}
    {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (recorded : Query prepared → CheckedRecording OuterQuestion OuterReply
      (Query prepared) (Reply prepared cached request) Transport (Reply prepared cached request))
    (direct : Query prepared →
      Protocol (Query prepared) (Reply prepared cached request) (Reply prepared cached request))
    (outer : OuterQuestion → OuterReply) (inner : Query prepared → Reply prepared cached request)
    (agrees : ∀ question, ((recorded question).run outer).value = .ok ((direct question).run inner))
    (bank : List (NumericalPoint source)) (question : Common.Observation.Query) :
    ((commonPointWithQuery prepared cached request recorded bank question).run outer).value =
      .ok ((commonPointWithQuery prepared cached request direct bank question).run inner) := by
  unfold commonPointWithQuery
  cases NumericalPoint.findSufficient bank question.val.start request with
  | some retained => rfl
  | none => exact CheckedRecording.map_run_agreement _ _ _ outer inner (agrees _)

/-- Matching tagged query procedures preserve the complete fresh-cell execution and its trace. -/
theorem freshWithQuery_run {OuterQuestion : Type v} {OuterReply : Type w} {Transport : Type x}
    {source : Fraction.Rational → BoundProcess} (modulus : Rational.Uniform.Numerical source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    (recorded : Query prepared → CheckedRecording OuterQuestion OuterReply
      (Query prepared) (Reply prepared cached request) Transport (Reply prepared cached request))
    (direct : Query prepared →
      Protocol (Query prepared) (Reply prepared cached request) (Reply prepared cached request))
    (outer : OuterQuestion → OuterReply) (inner : Query prepared → Reply prepared cached request)
    (agrees : ∀ question, ((recorded question).run outer).value = .ok ((direct question).run inner)) :
    ((freshWithQuery modulus cached request prepared same recorded).run outer).value =
      .ok ((freshWithQuery modulus cached request prepared same direct).run inner) := by
  unfold freshWithQuery
  apply CheckedRecording.map_run_agreement
  apply cellsWithPoint_run
  exact freshPointWithQuery_run prepared cached request recorded direct outer inner agrees

/-- Original tagged replies build the exact original fresh result without another producer run. -/
theorem freshWithQuery_original {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((freshWithQuery modulus cached request prepared rfl Protocol.query).run
      (originalReplyAll prepared cached request)).value = .ok ⟨CachedResult.build modulus cached request, rfl⟩ := by
  dsimp only
  unfold freshWithQuery
  change ((Protocol.map _ (cellsWithPoint _ _ _ _)).run _).value = _
  rw [Protocol.map_run_value, cellsWithPoint_original]
  · apply congrArg Except.ok
    apply Subtype.ext
    exact resultFromCells_eq modulus cached request _
  · intro entry
    unfold freshPointWithQuery
    cases NumericalPoint.findSufficient cached entry.val.start _ with
    | some retained => rfl
    | none =>
        change ((Protocol.map _ (Protocol.query _)).run _).value = _
        rw [Protocol.map_run_value]
        change (checkCachedReply _ _ _ (originalCachedReply _ _ _)).mapError _ = _
        dsimp only [checkCachedReply, originalCachedReply]
        rw [dite_eq_left rfl]
        rfl

/-- Assemble the actual refined continuation from the returned fresh result and common observations. -/
@[expose] def fromCertified {source : Fraction.Rational → BoundProcess} (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (fresh : CertifiedResult modulus (Producer.effectiveBank previous cached) request)
    (common : Common.Observation.Certified (available previous (Producer.effectiveBank previous cached) fresh.val)
      previous fresh.val.frontier request) :
    Producer.Continuation (producer modulus) previous := by
  have split : IntegrationFrontierRefines common.val.intersection.cells previous.cells := by
    rw [common.property]
    exact CommonReadings.commonReadingsCached_intersection_refines previous fresh.val.frontier
      (available previous (Producer.effectiveBank previous cached) fresh.val) request
  exact .refined request cached fresh.val fresh.property common.val split

/-- Returned certified data assemble to the original cache-aware continuation. -/
theorem fromCertified_eq {source : Fraction.Rational → BoundProcess} (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (fresh : CertifiedResult modulus (Producer.effectiveBank previous cached) request)
    (common : Common.Observation.Certified (available previous (Producer.effectiveBank previous cached) fresh.val)
      previous fresh.val.frontier request)
    (notAccurate : ¬ (integralBound previous.cells).width < request.tolerance) :
    fromCertified modulus previous cached request fresh common =
      (producer modulus).advanceCached cached previous request := by
  cases fresh with
  | mk fresh fresh_eq =>
    cases fresh_eq
    cases common with
    | mk common common_eq =>
      cases common_eq
      unfold fromCertified Producer.advanceCached Producer.advanceWithBank available
      rw [dite_eq_right notAccurate]
      rfl

/-- A returned continuation retaining its equality to the original cache-aware request. -/
abbrev CertifiedStep {source : Fraction.Rational → BoundProcess} (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cached : List (NumericalPoint source)) (request : AccuracyRequest) :=
  {step : Producer.Continuation (producer modulus) previous //
    step = (producer modulus).advanceCached cached previous request}

/-- Execute a refining numerical request from its retained preparation and point bank.

The equality witnesses connect both supplied objects to the original request;
the executable fresh and common observations consume those supplied objects. -/
@[expose] def refiningWithQuery {M : Type → Type u} [Monad M] {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (preparedEq : prepared = Preparation.prepare modulus request)
    (effective : List (NumericalPoint source)) (effectiveEq : effective = Producer.effectiveBank previous cached)
    (notAccurate : ¬ (integralBound previous.cells).width < request.tolerance)
    (query : Query prepared → M (Reply prepared effective request)) :
    M (Except (Failure prepared) (CertifiedStep modulus previous cached request)) := do
  let result ← freshWithQuery modulus effective request prepared preparedEq query
  match result with
  | .error invalid => pure (.error invalid)
  | .ok fresh =>
      let bank := available previous effective fresh.val
      (fun result => result.map fun common =>
        let originalFresh : CertifiedResult modulus (Producer.effectiveBank previous cached) request :=
          effectiveEq ▸ fresh
        have sameCommon : Common.Observation.Certified bank previous fresh.val.frontier request =
            Common.Observation.Certified
              (available previous (Producer.effectiveBank previous cached) originalFresh.val)
              previous originalFresh.val.frontier request := by
          cases effectiveEq
          rfl
        let originalCommon := cast sameCommon common
        (⟨fromCertified modulus previous cached request originalFresh originalCommon,
          fromCertified_eq modulus previous cached request originalFresh originalCommon notAccurate⟩ :
            CertifiedStep modulus previous cached request)) <$>
          Common.Observation.certifiedWithPoint bank previous fresh.val.frontier request
            (fun entry => commonPointWithQuery prepared effective request query bank
              (Common.Observation.entryQuery _ entry))

/-- Execute a refining request from the supplied preparation and effective bank. -/
@[expose] def certifiedRefiningPrepared {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (preparedEq : prepared = Preparation.prepare modulus request)
    (effective : List (NumericalPoint source)) (effectiveEq : effective = Producer.effectiveBank previous cached)
    (notAccurate : ¬ (integralBound previous.cells).width < request.tolerance) :
    Protocol (Query prepared) (Reply prepared effective request)
      (Except (Failure prepared) (CertifiedStep modulus previous cached request)) :=
  refiningWithQuery modulus previous cached request prepared preparedEq effective effectiveEq notAccurate Protocol.query

/-- Matching tagged queries preserve the returned refining step and its complete execution. -/
theorem refiningWithQuery_run {OuterQuestion : Type v} {OuterReply : Type w} {Transport : Type x}
    {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (preparedEq : prepared = Preparation.prepare modulus request)
    (effective : List (NumericalPoint source)) (effectiveEq : effective = Producer.effectiveBank previous cached)
    (notAccurate : ¬ (integralBound previous.cells).width < request.tolerance)
    (recorded : Query prepared → CheckedRecording OuterQuestion OuterReply
      (Query prepared) (Reply prepared effective request) Transport (Reply prepared effective request))
    (direct : Query prepared → Protocol (Query prepared) (Reply prepared effective request)
      (Reply prepared effective request))
    (outer : OuterQuestion → OuterReply) (inner : Query prepared → Reply prepared effective request)
    (agrees : ∀ question, ((recorded question).run outer).value = .ok ((direct question).run inner)) :
    ((refiningWithQuery modulus previous cached request prepared preparedEq effective effectiveEq notAccurate
      recorded).run outer).value =
      .ok ((refiningWithQuery modulus previous cached request prepared preparedEq effective effectiveEq notAccurate
        direct).run inner) := by
  unfold refiningWithQuery
  apply CheckedRecording.bind_run_agreement
  · exact freshWithQuery_run modulus effective request prepared preparedEq recorded direct outer inner agrees
  · cases ((freshWithQuery modulus effective request prepared preparedEq direct).run inner).value with
    | error invalid => rfl
    | ok fresh =>
        apply CheckedRecording.map_run_agreement
        apply Common.Observation.certifiedWithPoint_run
        intro entry
        exact commonPointWithQuery_run prepared effective request recorded direct outer inner agrees _ _

/-- Execute the saved numerical request and retain the returned continuation's original ownership. -/
@[expose] def withBankAndQuery {M : Type → Type u} [Monad M] {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cachedBank : Unit → List (NumericalPoint source)) (request : AccuracyRequest)
    (query : Query (Preparation.prepare modulus request) →
      M (Reply (Preparation.prepare modulus request) (Producer.effectiveBank previous (cachedBank ())) request)) :
    let prepared := Preparation.prepare modulus request
    M (Except (Failure prepared) (CertifiedStep modulus previous (cachedBank ()) request)) := by
  if accurate : (integralBound previous.cells).width < request.tolerance then
    have same : (Producer.Continuation.reused request accurate : Producer.Continuation (producer modulus) previous) =
        (producer modulus).advanceCached (cachedBank ()) previous request := by
      unfold Producer.advanceCached Producer.advanceWithBank
      rw [dite_eq_left accurate]
    exact pure (.ok ⟨.reused request accurate, same⟩)
  else
    let cached := cachedBank ()
    let effective := Producer.effectiveBank previous cached
    let prepared := Preparation.prepare modulus request
    exact refiningWithQuery modulus previous cached request prepared rfl effective rfl accurate query

/-- Execute the saved numerical request and retain its original continuation owner. -/
@[expose] def certifiedComputationWithBank {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cachedBank : Unit → List (NumericalPoint source))
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (Reply prepared (Producer.effectiveBank previous (cachedBank ())) request)
      (Except (Failure prepared) (CertifiedStep modulus previous (cachedBank ()) request)) :=
  withBankAndQuery modulus previous cachedBank request Protocol.query

/-- Successful forwarding retains the entire continuation execution and its tagged inner trace. -/
theorem withBankAndQuery_run {OuterQuestion : Type v} {OuterReply : Type w} {Transport : Type x}
    {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cachedBank : Unit → List (NumericalPoint source)) (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) → Protocol OuterQuestion OuterReply
      (Except Transport (Reply (Preparation.prepare modulus request)
        (Producer.effectiveBank previous (cachedBank ())) request)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query (Preparation.prepare modulus request) →
      Reply (Preparation.prepare modulus request) (Producer.effectiveBank previous (cachedBank ())) request)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((withBankAndQuery modulus previous cachedBank request (CheckedRecording.query forward)).run outer).value =
      .ok ((certifiedComputationWithBank modulus previous cachedBank request).run inner) := by
  unfold certifiedComputationWithBank withBankAndQuery
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · rw [dite_eq_left accurate, dite_eq_left accurate]
    rfl
  · rw [dite_eq_right accurate, dite_eq_right accurate]
    apply refiningWithQuery_run
    intro question
    rw [CheckedRecording.query_run_value, agrees]
    rfl

/-- Execute the saved numerical request with its supplied cached point bank. -/
@[expose] def certifiedComputation {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (Reply prepared (Producer.effectiveBank previous cached) request)
      (Except (Failure prepared) (CertifiedStep modulus previous cached request)) :=
  certifiedComputationWithBank modulus previous (fun _ => cached) request

/-- Execute a numerical continuation while delaying its bank until refinement is needed. -/
@[expose] def computationWithBank {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (previous : NumericalFrontier source) (cachedBank : Unit → List (NumericalPoint source))
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (Reply prepared (Producer.effectiveBank previous (cachedBank ())) request)
      (Except (Failure prepared) (Producer.Continuation (producer modulus) previous)) :=
  (certifiedComputationWithBank modulus previous cachedBank request).map fun returned => returned.map Subtype.val

/-- Execute the original saved numerical request through its actual point-process observations. -/
@[expose] def computation {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (Reply prepared (Producer.effectiveBank previous cached) request)
      (Except (Failure prepared) (Producer.Continuation (producer modulus) previous)) :=
  (certifiedComputation modulus previous cached request).map fun returned => returned.map Subtype.val

/-- A satisfied saved frontier returns immediately without a numerical point request. -/
theorem computation_reused {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (accurate : (integralBound previous.cells).width < request.tolerance)
    (oracle : Query (Preparation.prepare modulus request) →
      Reply (Preparation.prepare modulus request) (Producer.effectiveBank previous cached) request) :
    ((computation modulus previous cached request).run oracle).value = .ok (.reused request accurate) ∧
      ((computation modulus previous cached request).run oracle).trace = [] := by
  unfold computation certifiedComputation certifiedComputationWithBank withBankAndQuery
  rw [dite_eq_left accurate]
  exact ⟨rfl, rfl⟩

/-- Original execution returns the certified cache-aware numerical continuation. -/
theorem certifiedComputation_original {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((certifiedComputation modulus previous cached request).run
      (originalReplyAll prepared (Producer.effectiveBank previous cached) request)).value =
      .ok ⟨(producer modulus).advanceCached cached previous request, rfl⟩ := by
  let prepared := Preparation.prepare modulus request
  change ((certifiedComputation modulus previous cached request).run
    (originalReplyAll prepared (Producer.effectiveBank previous cached) request)).value = _
  unfold certifiedComputation certifiedComputationWithBank withBankAndQuery
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · rw [dite_eq_left accurate]
    apply congrArg Except.ok
    apply Subtype.ext
    change Producer.Continuation.reused request accurate = (producer modulus).advanceCached cached previous request
    unfold Producer.advanceCached Producer.advanceWithBank
    rw [dite_eq_left accurate]
  · rw [dite_eq_right accurate]
    dsimp only
    unfold refiningWithQuery
    change ((Protocol.bind (freshWithQuery modulus (Producer.effectiveBank previous cached) request
      (Preparation.prepare modulus request) rfl Protocol.query) _).run _).value = _
    rw [Protocol.bind_run_value, freshWithQuery_original]
    dsimp only
    change ((Protocol.map _ (Common.Observation.certifiedWithPoint _ _ _ _ _)).run _).value = _
    rw [Protocol.map_run_value, Common.Observation.certifiedWithPoint_original]
    · apply congrArg Except.ok
      apply Subtype.ext
      exact fromCertified_eq modulus previous cached request _ _ accurate
    · intro entry
      unfold commonPointWithQuery
      cases NumericalPoint.findSufficient _ _ _ with
      | some retained => rfl
      | none =>
          change ((Protocol.map _ (Protocol.query _)).run _).value = _
          rw [Protocol.map_run_value]
          dsimp only [Protocol.query, checkCommon, originalReplyAll]
          rw [dite_eq_left rfl]
          change (Common.Observation.checkReply _ _ _ (Common.Observation.originalReply _ _ _)).mapError _ = _
          dsimp only [Common.Observation.checkReply, Common.Observation.originalReply]
          rw [dite_eq_left rfl]
          rfl

/-- Original execution returns the complete cache-aware numerical continuation. -/
theorem computation_original {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((computation modulus previous cached request).run
      (originalReplyAll prepared (Producer.effectiveBank previous cached) request)).value =
      .ok ((producer modulus).advanceCached cached previous request) := by
  change (((certifiedComputation modulus previous cached request).map fun returned =>
    returned.map Subtype.val).run
      (originalReplyAll (Preparation.prepare modulus request)
        (Producer.effectiveBank previous cached) request)).value = _
  rw [Protocol.map_run_value, certifiedComputation_original]
  rfl

/-- Exact replay returns the complete numerical continuation without repeating its displayed requests. -/
theorem computation_replay {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let program := computation modulus previous cached request
    program.replayExact
      (program.run (originalReplyAll prepared (Producer.effectiveBank previous cached) request)).trace =
      .ok (.ok ((producer modulus).advanceCached cached previous request)) := by
  let prepared := Preparation.prepare modulus request
  let program := computation modulus previous cached request
  change program.replayExact
    (program.run (originalReplyAll prepared (Producer.effectiveBank previous cached) request)).trace = _
  rw [program.replayExact_run, computation_original]

/-- Changes outside the displayed point requests preserve the complete continuation and ordered trace. -/
theorem payload_erasure {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (previous : NumericalFrontier source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) {Payload : Type} (payload : Payload)
    (outside : Payload → Query (Preparation.prepare modulus request) →
      Reply (Preparation.prepare modulus request) (Producer.effectiveBank previous cached) request) :
    let prepared := Preparation.prepare modulus request
    let program := computation modulus previous cached request
    program.run (Boundary.Trace.overlay
      (program.run (originalReplyAll prepared (Producer.effectiveBank previous cached) request)).trace
      (outside payload)) = program.run (originalReplyAll prepared (Producer.effectiveBank previous cached)
        request) :=
  (computation modulus previous cached request).annotation_erasure
    (originalReplyAll (Preparation.prepare modulus request) (Producer.effectiveBank previous cached) request)
    payload outside

/-- A returned numerical history retaining its equality to the original persistent request. -/
abbrev CertifiedState {source : Fraction.Rational → BoundProcess} (modulus : Rational.Uniform.Numerical source)
    (state : (producer modulus).integrationProcess.State) (request : AccuracyRequest) :=
  {next : (producer modulus).integrationProcess.State //
    next = (producer modulus).integrationProcess.request state request.tolerance request.positive}

/-- Extend the actual saved history with the returned certified continuation. -/
@[expose] def stateFromStep {source : Fraction.Rational → BoundProcess}
    (modulus : Rational.Uniform.Numerical source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (step : CertifiedStep modulus state.1 ((producer modulus).retainedReadings state.2) request) :
    CertifiedState modulus state request :=
  ⟨⟨step.val.frontier, RefiningController.History.next state.2 step.val⟩,
    congrArg (fun continuation : Producer.Continuation (producer modulus) state.1 =>
      (⟨continuation.frontier, RefiningController.History.next state.2 continuation⟩ :
        (producer modulus).integrationProcess.State)) step.property⟩

/-- Observe a persistent request and retain the actual returned history with its original ownership. -/
@[expose] def certifiedHistoryComputation {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (state : (producer modulus).integrationProcess.State) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared)
      (Reply prepared (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request)
      (Except (Failure prepared) (CertifiedState modulus state request)) :=
  (certifiedComputationWithBank modulus state.1
    (fun _ => (producer modulus).retainedReadings state.2) request).map
      (fun returned => returned.map (stateFromStep modulus state request))

/-- Forward a persistent numerical request, retaining the complete tagged continuation execution.

Raw replies are recorded before operation, bank and occurrence checks. Thus a
domain failure retains its inner trace, while a transport failure remains
separate and the physical outer trace records all attempted forwarding. -/
@[expose] def certifiedHistoryComputationWith {OuterQuestion : Type v} {OuterReply : Type w} {Transport : Type x}
    {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) → Protocol OuterQuestion OuterReply
      (Except Transport (Reply (Preparation.prepare modulus request)
        (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request))) :
    CheckedRecording OuterQuestion OuterReply (Query (Preparation.prepare modulus request))
      (Reply (Preparation.prepare modulus request)
        (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request) Transport
      (Except (Failure (Preparation.prepare modulus request)) (CertifiedState modulus state request)) :=
  CheckedRecording.map (fun returned => returned.map (stateFromStep modulus state request))
    (withBankAndQuery modulus state.1 (fun _ => (producer modulus).retainedReadings state.2) request
      (CheckedRecording.query forward))

/-- Successful history forwarding preserves the entire direct execution, including typed domain failures. -/
theorem certifiedHistoryComputationWith_run {OuterQuestion : Type v} {OuterReply : Type w} {Transport : Type x}
    {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) → Protocol OuterQuestion OuterReply
      (Except Transport (Reply (Preparation.prepare modulus request)
        (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query (Preparation.prepare modulus request) → Reply (Preparation.prepare modulus request)
      (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((certifiedHistoryComputationWith modulus state request forward).run outer).value =
      .ok ((certifiedHistoryComputation modulus state request).run inner) := by
  unfold certifiedHistoryComputationWith certifiedHistoryComputation
  apply CheckedRecording.map_run_agreement
  exact withBankAndQuery_run modulus state.1 (fun _ => (producer modulus).retainedReadings state.2)
    request forward outer inner agrees

/-- Original execution retains the original persistent state as the returned certified history. -/
theorem certifiedHistoryComputation_original {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (state : (producer modulus).integrationProcess.State) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let cached := (producer modulus).retainedReadings state.2
    ((certifiedHistoryComputation modulus state request).run
      (originalReplyAll prepared (Producer.effectiveBank state.1 cached) request)).value =
      .ok ⟨(producer modulus).integrationProcess.request state request.tolerance request.positive, rfl⟩ := by
  unfold certifiedHistoryComputation
  dsimp only
  have original := certifiedComputation_original modulus state.1 ((producer modulus).retainedReadings state.2) request
  unfold certifiedComputation at original
  rw [Protocol.map_run_value, original]
  rfl

/-- Observe the public persistent numerical request from its actual retained history. -/
@[expose] def historyComputation {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared)
      (Reply prepared (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request)
      (Except (Failure prepared) (producer modulus).integrationProcess.State) :=
  (computationWithBank modulus state.1
    (fun _ => (producer modulus).retainedReadings state.2) request).map fun returned =>
    returned.map fun step => ⟨step.frontier, RefiningController.History.next state.2 step⟩

/-- Continue a persistent refining request from its retained preparation and point bank.

The supplied preparation and effective bank belong to this same request and
history; the resulting program retains the original continuation and state. -/
@[expose] def historyRefiningPrepared {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)] (modulus : Rational.Uniform.Numerical source)
    (state : (producer modulus).integrationProcess.State) (request : AccuracyRequest)
    (prepared : Preparation modulus) (preparedEq : prepared = Preparation.prepare modulus request)
    (cached : List (NumericalPoint source))
    (_cachedEq : cached = (producer modulus).retainedReadings state.2)
    (effective : List (NumericalPoint source)) (effectiveEq : effective = Producer.effectiveBank state.1 cached)
    (notAccurate : ¬ (integralBound state.1.cells).width < request.tolerance) :
    Protocol (Query prepared) (Reply prepared effective request)
      (Except (Failure prepared) (producer modulus).integrationProcess.State) :=
  ((certifiedRefiningPrepared modulus state.1 cached request prepared preparedEq effective effectiveEq notAccurate).map
    fun returned => returned.map Subtype.val).map fun returned =>
      returned.map fun step => ⟨step.frontier, RefiningController.History.next state.2 step⟩

/-- Original execution returns the complete next public numerical integration state. -/
theorem historyComputation_original {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let cached := (producer modulus).retainedReadings state.2
    ((historyComputation modulus state request).run
      (originalReplyAll prepared (Producer.effectiveBank state.1 cached) request)).value =
      .ok ((producer modulus).integrationProcess.request state request.tolerance request.positive) := by
  let prepared := Preparation.prepare modulus request
  let cached := (producer modulus).retainedReadings state.2
  change (((computation modulus state.1 cached request).map fun returned =>
    returned.map fun step => (⟨step.frontier, RefiningController.History.next state.2 step⟩ :
      (producer modulus).integrationProcess.State)).run
      (originalReplyAll prepared (Producer.effectiveBank state.1 cached) request)).value = _
  rw [Protocol.map_run_value, computation_original]
  rfl

/-- Exact replay recovers the complete public numerical integration history. -/
theorem historyComputation_replay {source : Fraction.Rational → BoundProcess} [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let cached := (producer modulus).retainedReadings state.2
    let program := historyComputation modulus state request
    program.replayExact
      (program.run (originalReplyAll prepared (Producer.effectiveBank state.1 cached) request)).trace =
      .ok (.ok ((producer modulus).integrationProcess.request state request.tolerance request.positive)) := by
  let prepared := Preparation.prepare modulus request
  let cached := (producer modulus).retainedReadings state.2
  let program := historyComputation modulus state request
  change program.replayExact
    (program.run (originalReplyAll prepared (Producer.effectiveBank state.1 cached) request)).trace = _
  rw [program.replayExact_run, historyComputation_original]

/-- Replies outside the public numerical request trace preserve its complete state and ordered trace. -/
theorem historyComputation_payload_erasure {source : Fraction.Rational → BoundProcess}
    [DecidableEq (NumericalPoint source)]
    (modulus : Rational.Uniform.Numerical source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) {Payload : Type} (payload : Payload)
    (outside : Payload → Query (Preparation.prepare modulus request) →
      Reply (Preparation.prepare modulus request)
        (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request) :
    let prepared := Preparation.prepare modulus request
    let cached := (producer modulus).retainedReadings state.2
    let program := historyComputation modulus state request
    program.run (Boundary.Trace.overlay
      (program.run (originalReplyAll prepared (Producer.effectiveBank state.1 cached) request)).trace
      (outside payload)) = program.run (originalReplyAll prepared (Producer.effectiveBank state.1 cached)
        request) :=
  (historyComputation modulus state request).annotation_erasure
    (originalReplyAll (Preparation.prepare modulus request)
      (Producer.effectiveBank state.1 ((producer modulus).retainedReadings state.2)) request)
    payload outside

end Purelib.Integration.NumericalFrontier.Continuous.Observation.Continuation

end
