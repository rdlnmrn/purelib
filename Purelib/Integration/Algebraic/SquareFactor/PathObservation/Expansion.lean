module

public import Purelib.Integration.Algebraic.SquareFactor.PathObservation
public import Purelib.Integration.Algebraic.SquareFactor.IntegrationProgram.Observation
public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Expansion

open Purelib.CCL.Progressive

/-!
# Canonical path observations with original source construction displayed

Initial isolation, preparation and cell construction run once and return
the original initial layer. Every model handler starts from that same
retained layer and records its actual chronological refinement requests.
The original observer consumes the resulting cached models, retaining its
complete outer execution and ordered inner source trace. Replay invokes
neither initial preparation nor subsequent source callbacks.
-/

public section

namespace Purelib.Integration.Algebraic.SquareFactor.PathObservation

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Computation.Query
open Purelib.Integration.Program.Gaussian.CCL.Replay

namespace Expansion

variable {polynomial : SquareFactor.GaussianPolynomial} {differential : SquareFactor.Request}
  {prepared : SquareFactor.Prepared polynomial differential} {segment : PathInput.Segment}
  {data : PathInput.Data prepared segment}

/-- The original unit-accuracy request used once by initial source preparation. -/
def initialResolution (safe : data.Safe) := Accuracy.resolve safe 1 (by decide) 1 (by decide)

/-- The original initialization questions at its exact canonical unit request. -/
abbrev InitialQuestion (safe : data.Safe) (sheet : Fin 2) :=
  IntegrationLayers.Observation.InitialQuestion safe sheet (initialResolution safe)

/-- The original initialization replies at the same exact unit request. -/
abbrev InitialReply (safe : data.Safe) (sheet : Fin 2) :=
  IntegrationLayers.Observation.InitialReply safe sheet (initialResolution safe)

/-- Chronological source questions retaining the original canonical initial-layer identity. -/
abbrev RefinementQuestion (safe : data.Safe) (sheet : Fin 2) :=
  IntegrationProgram.Observation.Question (IntegrationLayers.initial safe sheet)

/-- Original chronological source replies at the same retained canonical initial-layer owner. -/
abbrev RefinementReply (safe : data.Safe) (sheet : Fin 2) :=
  IntegrationProgram.Observation.Reply (IntegrationLayers.initial safe sheet)

/-- An initialization or chronological-refinement request retaining its exact original source ownership. -/
abbrev Question (safe : data.Safe) (sheet : Fin 2) :=
  Sum (InitialQuestion safe sheet) (RefinementQuestion safe sheet)

/-- Stage requests compare their original initialization or chronological positions. -/
instance {safe : data.Safe} {sheet : Fin 2} : DecidableEq (Question safe sheet) := fun left right =>
  match left, right with
  | .inl first, .inl second =>
      match (inferInstance : DecidableEq (InitialQuestion safe sheet)) first second with
      | .isTrue same => .isTrue (congrArg Sum.inl same)
      | .isFalse different => .isFalse (fun equal => by cases equal; exact different rfl)
  | .inr first, .inr second =>
      match (inferInstance : DecidableEq (RefinementQuestion safe sheet)) first second with
      | .isTrue same => .isTrue (congrArg Sum.inr same)
      | .isFalse different => .isFalse (fun equal => by cases equal; exact different rfl)
  | .inl _, .inr _ => .isFalse (fun equal => by cases equal)
  | .inr _, .inl _ => .isFalse (fun equal => by cases equal)

/-- The complete initialization or chronological reply with the same retained source and cache owners. -/
abbrev Reply (safe : data.Safe) (sheet : Fin 2) :=
  Sum (InitialReply safe sheet) (RefinementReply safe sheet)

set_option genInjectivity false in
/-- A reply has the wrong source-construction stage or violates its original checking boundary. -/
inductive Invalidity : Type 1 where
  /-- Initial construction received a successor reply. -/ | expectedInitial
  /-- Successor construction received an initial reply. -/ | expectedRefinement
  /-- Retain the original initialization invalidity. -/ | initial (invalid : OwnedCells.Preparation.Invalidity)
  /-- Retain the original chronological invalidity and its complete position evidence. -/ | refinement
      (invalid : IntegrationProgram.Observation.Invalidity)

/-- The complete original outer observation value and ordered model-query execution. -/
abbrev Execution := Basic.Execution Nat CachedModel (Except Data.CCL.Transducer.Replay.Failure Observation)

/-- Execute original initialization once per request or use the actual parent carried by a chronological question. -/
def answer (safe : data.Safe) (sheet : Fin 2) : Question safe sheet → Reply safe sheet :=
  let resolution := initialResolution safe
  fun question =>
    match question with
    | .inl question => .inl (IntegrationLayers.Observation.initialAnswer safe sheet resolution question)
    | .inr question => .inr (IntegrationProgram.Observation.answer question)

/-- Forward initialization and reject a chronological reply at that boundary. -/
private def initialHandler (safe : data.Safe) (sheet : Fin 2) (question : InitialQuestion safe sheet) :
    ExceptT Invalidity (Protocol (Question safe sheet) (Reply safe sheet)) (InitialReply safe sheet) :=
  ExceptT.mk ((Protocol.query (.inl question)).map fun reply => match reply with
    | .inl actual => .ok actual
    | .inr _ => .error .expectedInitial)

/-- Forward a successor request and reject an initialization reply at that boundary. -/
private def refinementHandler (safe : data.Safe) (sheet : Fin 2) (question : RefinementQuestion safe sheet) :
    ExceptT Invalidity (Protocol (Question safe sheet) (Reply safe sheet)) (RefinementReply safe sheet) :=
  ExceptT.mk ((Protocol.query (.inr question)).map fun reply => match reply with
    | .inl _ => .error .expectedRefinement
    | .inr actual => .ok actual)

/-- Build the initial layer once from finite source procedures, retaining its actual returned caches. -/
private def initialConstruction (safe : data.Safe) (sheet : Fin 2) :
    Protocol (Question safe sheet) (Reply safe sheet)
      (Except Invalidity (IntegrationLayers.Observation.InitialRealization safe sheet)) :=
  let resolution := initialResolution safe
  (IntegrationLayers.Observation.initialUsing safe sheet resolution rfl (initialHandler safe sheet)).run.map
    fun result => match result with
      | .error invalid => .error invalid
      | .ok actual => actual.mapError Invalidity.initial

/-- Read the complete original stage cache from the actual returned layer without reconstructing its source. -/
private def cachedLayer {safe : data.Safe} {sheet : Fin 2} {index : Nat}
    (actual : IntegrationProgram.Observation.Realization (IntegrationLayers.initial safe sheet) index) : CachedModel :=
  (IntegrationProgram.Observation.ModelRealization.ofLayer actual).val

/-- Construct a model from the shared actual initial layer and its finite chronological source calls. -/
private def modelConstruction (safe : data.Safe) (sheet : Fin 2)
    (start : IntegrationLayers.Observation.InitialRealization safe sheet) (index : Nat) :
    Protocol (Question safe sheet) (Reply safe sheet) (Except Invalidity CachedModel) :=
  let actual := fun read : IntegrationProgram.Observation.Question start.val →
      ExceptT Invalidity (Protocol (Question safe sheet) (Reply safe sheet))
        (IntegrationProgram.Observation.Reply start.val) =>
    IntegrationProgram.Observation.layerFromUsing start.val read index
  let retained := start.property ▸ actual
  (retained (refinementHandler safe sheet)).run.map fun result => match result with
    | .error invalid => .error invalid
    | .ok actual => match actual with
      | .error invalid => .error (.refinement invalid)
      | .ok layer => .ok (cachedLayer layer)

/-- Continue on the shared retained initial source, preserving first failure and both actual request logs. -/
private def continueObservation (safe : data.Safe) (sheet : Fin 2) (query : ObservationRequest) (count : Nat)
    (result : Except Invalidity (IntegrationLayers.Observation.InitialRealization safe sheet)) :
    Protocol (Question safe sheet) (Reply safe sheet) (Except Invalidity Execution) :=
  match result with
  | .error invalid => .pure (.error invalid)
  | .ok start =>
      let source := Source.ofInitial safe sheet start.val start.property
      let control := IntegrationReplay.control source.value
      Observation.Expansion.computationChecked (modelConstruction safe sheet start) control query count

/-- Record the original observer, its complete model log and ordered initialization/refinement source trace. -/
def computation (safe : data.Safe) (sheet : Fin 2) (query : ObservationRequest) (count : Nat) :
    Protocol (Question safe sheet) (Reply safe sheet) (Except Invalidity Execution) :=
  (initialConstruction safe sheet).bind (continueObservation safe sheet query count)

/-- Canonical source replies preserve the complete retained initial-layer cache through checked forwarding. -/
private theorem initialConstruction_value (safe : data.Safe) (sheet : Fin 2) :
    ((initialConstruction safe sheet).run (answer safe sheet)).value =
      .ok ⟨IntegrationLayers.initial safe sheet, rfl⟩ := by
  have before := IntegrationLayers.Observation.initialUsing_returns
    ((Protocol.Returns.ofRun (answer safe sheet)).exceptT Invalidity)
    safe sheet (initialResolution safe) rfl (initialHandler safe sheet) (fun _ => rfl)
  unfold initialConstruction
  rewrite [Protocol.map_run_value, before]
  rfl

/-- The actual returned chronological layer supplies the same complete original canonical stage cache. -/
private theorem cachedLayer_eq {safe : data.Safe} {sheet : Fin 2} {index : Nat}
    (actual : IntegrationProgram.Observation.Realization (IntegrationLayers.initial safe sheet) index) :
    cachedLayer actual = (IntegrationProgram.cached safe sheet).stage index :=
  (IntegrationProgram.Observation.ModelRealization.ofLayer actual).property.trans
    (congrArg (fun source => source.stage index)
      (IntegrationProgram.cachedFrom_eq_cached safe sheet (IntegrationLayers.initial safe sheet) rfl))

/-- Actual chronological callbacks preserve the original stage while consuming the shared returned initial layer. -/
private theorem modelConstruction_value (safe : data.Safe) (sheet : Fin 2)
    (start : IntegrationLayers.Observation.InitialRealization safe sheet) (index : Nat) :
    ((modelConstruction safe sheet start index).run (answer safe sheet)).value =
      .ok ((IntegrationProgram.cached safe sheet).stage index) := by
  have canonical : start = ⟨IntegrationLayers.initial safe sheet, rfl⟩ := Subtype.ext start.property
  rewrite [canonical]
  have before := IntegrationProgram.Observation.layerFromUsing_returns
    ((Protocol.Returns.ofRun (answer safe sheet)).exceptT Invalidity)
    (IntegrationLayers.initial safe sheet) (refinementHandler safe sheet) (fun _ => rfl) index
  unfold modelConstruction
  rewrite [Protocol.map_run_value, before]
  exact congrArg Except.ok (cachedLayer_eq _)

/-- Shared-source model handlers preserve the complete original observer execution and ordered model log. -/
private theorem continueObservation_value (safe : data.Safe) (sheet : Fin 2) (query : ObservationRequest) (count : Nat)
    (start : IntegrationLayers.Observation.InitialRealization safe sheet) :
    ((continueObservation safe sheet query count (.ok start)).run (answer safe sheet)).value =
      .ok ((Observation.Basic.computation (IntegrationReplay.control
        (IntegrationProgram.cached safe sheet)) query count).run (IntegrationProgram.cached safe sheet).stage) := by
  unfold continueObservation
  rewrite [Observation.Expansion.computationChecked_value _ _ _ _ _ _
    (modelConstruction_value safe sheet start)]
  rewrite [Source.ofInitial_eq_canonical]
  rfl

/-- Canonical source replies retain the complete original observation and every model-query occurrence. -/
theorem computation_value (safe : data.Safe) (sheet : Fin 2) (query : ObservationRequest) (count : Nat) :
    ((computation safe sheet query count).run (answer safe sheet)).value =
      .ok ((Observation.Basic.computation (IntegrationReplay.control
        (IntegrationProgram.cached safe sheet)) query count).run (IntegrationProgram.cached safe sheet).stage) := by
  unfold computation
  rewrite [Protocol.bind_run_value, initialConstruction_value]
  exact continueObservation_value safe sheet query count _

/-- Complete execution retains the original outer observer and its actual ordered source-construction trace. -/
theorem computation_execution (safe : data.Safe) (sheet : Fin 2) (query : ObservationRequest) (count : Nat) :
    let computation := computation safe sheet query count
    let oracle := answer safe sheet
    computation.run oracle =
      ⟨.ok ((Observation.Basic.computation (IntegrationReplay.control
        (IntegrationProgram.cached safe sheet)) query count).run (IntegrationProgram.cached safe sheet).stage),
        (computation.run oracle).trace⟩ :=
  Basic.Execution.ext (computation_value safe sheet query count) rfl

/-- Replay recovers the complete original observer from saved initialization and refinement receipts. -/
theorem computation_replay (safe : data.Safe) (sheet : Fin 2) (query : ObservationRequest) (count : Nat) :
    let computation := computation safe sheet query count
    let oracle := answer safe sheet
    computation.replayExact (computation.run oracle).trace =
      .ok (.ok ((Observation.Basic.computation (IntegrationReplay.control
        (IntegrationProgram.cached safe sheet)) query count).run (IntegrationProgram.cached safe sheet).stage)) :=
  ((computation safe sheet query count).replayExact_run _).trans
    (congrArg Except.ok (computation_value safe sheet query count))

/-- Changes outside reached canonical source requests preserve both complete executions and their ordered logs. -/
theorem payload_erasure {Payload : Type} (safe : data.Safe) (sheet : Fin 2) (query : ObservationRequest) (count : Nat)
    (payload : Payload) (outside : Payload → Question safe sheet → Reply safe sheet) :
    let computation := computation safe sheet query count
    let oracle := answer safe sheet
    computation.run (Boundary.Trace.overlay (computation.run oracle).trace (outside payload)) =
      computation.run oracle :=
  Protocol.annotation_erasure (computation safe sheet query count) (answer safe sheet) payload outside

end Expansion

end Purelib.Integration.Algebraic.SquareFactor.PathObservation
