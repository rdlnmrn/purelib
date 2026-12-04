module

public import Purelib.Integration.Algebraic.SquareFactor.IntegrationProgram
public import Purelib.Integration.Algebraic.SquareFactor.IntegrationLayers.Observation
import Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Chronological integration layers from the retained original initial layer

The initial layer is supplied once. Each successor construction receives
the actual returned parent and computes its next accuracy request once.
Questions retain that same parent and resolution; source execution uses
their actual caches. The original layer identity certifies every step and
allows complete replay without reconstruction of any earlier source call.
-/

public section

namespace Purelib.Integration.Algebraic.SquareFactor.IntegrationProgram

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Computation.Query

namespace Observation

universe v

variable {polynomial : SquareFactor.GaussianPolynomial} {request : SquareFactor.Request}
  {prepared : SquareFactor.Prepared polynomial request} {segment : PathInput.Segment}
  {data : PathInput.Data prepared segment} {safe : data.Safe}

/-- The actual retained layer with identity to its chronological construction from the same original initial layer. -/
abbrev Realization (start : IntegrationLayers.Layer safe 0) (index : Nat) :=
  {layer : IntegrationLayers.Layer safe index // layer = layerFrom start index}

set_option genInjectivity false in
/-- A next-layer request retaining the actual returned parent and its one computed original accuracy resolution. -/
structure Request (start : IntegrationLayers.Layer safe 0) (index : Nat) where
  /-- The actual chronological parent with its original construction identity. -/ parent : Realization start index
  /-- The supplied next quarter-radius resolution on the same original path. -/ resolution :
      Accuracy.Resolution data 1 (quarterRadius 1 (index + 1))
  /-- The request is the exact original next-target resolution. -/ resolution_eq : resolution =
      Accuracy.resolve safe 1 (by decide) (quarterRadius 1 (index + 1))
        (quarterRadius_pos (by decide) _)

namespace Request

/-- Compute the original next accuracy request once while retaining the actual returned chronological parent. -/
def ofParent {start : IntegrationLayers.Layer safe 0} {index : Nat} (parent : Realization start index) :
    Request start index :=
  ⟨parent, Accuracy.resolve safe 1 (by decide) (quarterRadius 1 (index + 1))
    (quarterRadius_pos (by decide) _), rfl⟩

/-- Requests at the same original chronological position have the same retained parent and resolution. -/
theorem eq {start : IntegrationLayers.Layer safe 0} {index : Nat} (first second : Request start index) :
    first = second := by
  cases first with
  | mk firstParent firstResolution firstResolutionEq =>
      cases second with
      | mk secondParent secondResolution secondResolutionEq =>
          cases firstParent with
          | mk firstLayer firstEq =>
              cases secondParent with
              | mk secondLayer secondEq =>
                  cases firstEq
                  cases secondEq
                  cases firstResolutionEq
                  cases secondResolutionEq
                  rfl

end Request

set_option genInjectivity false in
/-- A displayed source request on the actual retained parent and resolution at its original chronological index. -/
inductive Question (start : IntegrationLayers.Layer safe 0) where
  /-- Request one original next-layer source operation at this same retained chronological position. -/ | next
      (index : Nat) (request : Request start index)
      (question : IntegrationLayers.Observation.NextQuestion request.parent.val request.resolution)

/-- Compare chronological indices and original source requests without comparing any parent callbacks. -/
@[inline] instance {start : IntegrationLayers.Layer safe 0} : DecidableEq (Question start) := fun left right =>
  match left, right with
  | .next index first question, .next otherIndex second otherQuestion =>
      if same : index = otherIndex then by
        cases same
        cases Request.eq second first
        exact if equal : question = otherQuestion then
          .isTrue (congrArg (Question.next index first) equal)
        else .isFalse (fun same => by cases same; exact equal rfl)
      else .isFalse (fun equal => by cases equal; exact same rfl)

set_option genInjectivity false in
/-- The original next-layer source reply with its actual parent, request and chronological position. -/
inductive Reply (start : IntegrationLayers.Layer safe 0) where
  /-- Retain the complete original selected-bank or cell reply at the same original parent and index. -/ | next
      (index : Nat) (request : Request start index)
      (reply : IntegrationLayers.Observation.NextReply request.parent.val request.resolution)

set_option genInjectivity false in
/-- A reply belongs to a different chronological index or violates the original next-refinement checking boundary. -/
inductive Invalidity : Type 1 where
  /-- Retain the exact requested and reported chronological indices with their proved disagreement. -/ | index
      (expected reported : Nat) (different : reported ≠ expected)
  /-- Retain the original next-refinement invalidity at the exact requested chronological position. -/ | refinement
      (index : Nat) (invalid : UniformRefinement.Observation.Invalidity)

/-- Execute the original source operation from the actual parent and resolution carried by its displayed request. -/
def answer {start : IntegrationLayers.Layer safe 0} : Question start → Reply start
  | .next index request question =>
      .next index request (IntegrationLayers.Observation.nextAnswer request.parent.val request.resolution question)

/-- Check the actual chronological index and transport only the retained original request's ownership. -/
private def receive {start : IntegrationLayers.Layer safe 0} {index : Nat} (request : Request start index)
    (reply : Reply start) : Except Invalidity
      (IntegrationLayers.Observation.NextReply request.parent.val request.resolution) :=
  match reply with
  | .next reported retained actual =>
      if same : reported = index then by
        cases same
        exact .ok (Request.eq retained request ▸ actual)
      else .error (.index index reported same)

/-- Forward the next-layer request, rejecting replies from another chronological position. -/
private def handler {m : Type 1 → Type v} [Monad m]
    {start : IntegrationLayers.Layer safe 0} {index : Nat} (request : Request start index)
    (read : Question start → m (Reply start))
    (question : IntegrationLayers.Observation.NextQuestion request.parent.val request.resolution) :
    ExceptT Invalidity m (IntegrationLayers.Observation.NextReply request.parent.val request.resolution) :=
  ExceptT.mk (receive request <$> read (.next index request question))

/-- Assemble the next chronological layer from the exact returned next construction and original parent identity. -/
private def ofNext {start : IntegrationLayers.Layer safe 0} {index : Nat} (request : Request start index)
    (next : IntegrationLayers.Observation.NextRealization request.parent.val) : Realization start (index + 1) :=
  ⟨next.val.layer,
    (congrArg (fun next : IntegrationLayers.Next request.parent.val => next.layer) next.property).trans
      (congrArg (fun parent : IntegrationLayers.Layer safe index => (IntegrationLayers.Next.make parent).layer)
        request.parent.property)⟩

/-- Retain the exact chronological position when checking a returned next-layer construction. -/
private def receiveNext {start : IntegrationLayers.Layer safe 0} {index : Nat} (request : Request start index) :
    Except Invalidity (Except UniformRefinement.Observation.Invalidity
      (IntegrationLayers.Observation.NextRealization request.parent.val)) →
      Except Invalidity (Realization start (index + 1))
  | .error invalid => .error invalid
  | .ok (.error invalid) => .error (.refinement index invalid)
  | .ok (.ok next) => .ok (ofNext request next)

/-- Construct the returned parent's successor with one retained resolution and finite checked source calls. -/
private def successorUsing {m : Type 1 → Type v} [Monad m]
    {start : IntegrationLayers.Layer safe 0} {index : Nat} (parent : Realization start index)
    (read : Question start → m (Reply start)) : m (Except Invalidity (Realization start (index + 1))) :=
  let request := Request.ofParent parent
  receiveNext request <$> (IntegrationLayers.Observation.nextUsing request.parent.val request.resolution
    request.resolution_eq (handler request read)).run

/-- Construct a finite chronological layer sequence, passing each actual returned parent to its successor. -/
def layerFromUsing {m : Type 1 → Type v} [Monad m]
    (start : IntegrationLayers.Layer safe 0) (read : Question start → m (Reply start)) :
    (index : Nat) → m (Except Invalidity (Realization start index))
  | 0 => pure (.ok ⟨start, rfl⟩)
  | index + 1 => layerFromUsing start read index >>= fun result => match result with
      | .error invalid => pure (.error invalid)
      | .ok parent => successorUsing parent read

/-- Every successful realization retains exactly its original chronological layer. -/
private theorem realization_eq {start : IntegrationLayers.Layer safe 0} {index : Nat}
    (actual : Realization start index) : actual = ⟨IntegrationProgram.layerFrom start index, rfl⟩ := by
  cases actual with
  | mk layer same =>
      cases same
      rfl

/-- Correct source replies pass chronological checking at the same retained request. -/
private theorem handler_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    {start : IntegrationLayers.Layer safe 0} {index : Nat} (request : Request start index)
    (read : Question start → m (Reply start))
    (correct : ∀ question, laws.Holds (read question) (answer question))
    (question : IntegrationLayers.Observation.NextQuestion request.parent.val request.resolution) :
    (laws.exceptT Invalidity).Holds (handler request read question)
      (IntegrationLayers.Observation.nextAnswer request.parent.val request.resolution question) := by
  have same : receive request (answer (.next index request question)) =
      .ok (IntegrationLayers.Observation.nextAnswer request.parent.val request.resolution question) := by
    unfold receive answer
    dsimp only
    rewrite [dite_eq_left rfl]
    rfl
  have actual := laws.map (receive request) (correct (.next index request question))
  rewrite [same] at actual
  exact actual

/-- Original replies assemble the exact successor using the actual retained chronological parent. -/
private theorem successorUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    {start : IntegrationLayers.Layer safe 0} {index : Nat} (parent : Realization start index)
    (read : Question start → m (Reply start))
    (correct : ∀ question, laws.Holds (read question) (answer question)) :
    laws.Holds (successorUsing parent read)
      (.ok ⟨IntegrationProgram.layerFrom start (index + 1), rfl⟩) := by
  let request := Request.ofParent parent
  have before := IntegrationLayers.Observation.nextUsing_returns (laws.exceptT Invalidity)
    request.parent.val request.resolution request.resolution_eq (handler request read)
    (handler_returns laws request read correct)
  have after := laws.map (receiveNext request) before
  change laws.Holds _
    (Except.ok (ε := Invalidity) (ofNext request ⟨IntegrationLayers.Next.make request.parent.val, rfl⟩)) at after
  rewrite [realization_eq (ofNext request ⟨IntegrationLayers.Next.make request.parent.val, rfl⟩)] at after
  exact after

/-- Correct supplied callbacks retain every finite original chronological layer and its cached construction identity. -/
theorem layerFromUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    (start : IntegrationLayers.Layer safe 0) (read : Question start → m (Reply start))
    (correct : ∀ question, laws.Holds (read question) (answer question)) (index : Nat) :
    laws.Holds (layerFromUsing start read index) (.ok ⟨IntegrationProgram.layerFrom start index, rfl⟩) := by
  induction index with
  | zero => exact laws.pure _
  | succ index induction =>
      change laws.Holds (layerFromUsing start read index >>= fun result => match result with
        | .error invalid => pure (.error invalid)
        | .ok parent => successorUsing parent read) _
      apply laws.bind induction
      exact successorUsing_returns laws _ read correct

/-- Record the finite original layer sequence and every reached next-refinement source request. -/
def layerFrom (start : IntegrationLayers.Layer safe 0) (index : Nat) :
    Protocol (Question start) (Reply start) (Except Invalidity (Realization start index)) :=
  layerFromUsing start Protocol.query index

/-- Original replies preserve the exact chronological layer and complete construction identity. -/
theorem layerFrom_value (start : IntegrationLayers.Layer safe 0) (index : Nat) :
    ((layerFrom start index).run answer).value = .ok ⟨IntegrationProgram.layerFrom start index, rfl⟩ :=
  layerFromUsing_returns (Protocol.Returns.ofRun answer) start Protocol.query (fun _ => rfl) index

/-- Complete layer-sequence execution preserves the original layer and every chronological callback in order. -/
theorem layerFrom_execution (start : IntegrationLayers.Layer safe 0) (index : Nat) :
    (layerFrom start index).run answer =
      ⟨.ok ⟨IntegrationProgram.layerFrom start index, rfl⟩, ((layerFrom start index).run answer).trace⟩ :=
  Basic.Execution.ext (layerFrom_value start index) rfl

/-- Replay reconstructs the same finite original layer sequence from its saved source replies without callbacks. -/
theorem layerFrom_replay (start : IntegrationLayers.Layer safe 0) (index : Nat) :
    (layerFrom start index).replayExact ((layerFrom start index).run answer).trace =
      .ok (.ok ⟨IntegrationProgram.layerFrom start index, rfl⟩) :=
  ((layerFrom start index).replayExact_run answer).trans (congrArg Except.ok (layerFrom_value start index))

/-- Outside-request changes preserve the entire original chronological layer and ordered source trace. -/
theorem payload_erasure {Payload : Type} (start : IntegrationLayers.Layer safe 0) (index : Nat) (payload : Payload)
    (outside : Payload → Question start → Reply start) :
    let computation := layerFrom start index
    computation.run (Boundary.Trace.overlay (computation.run answer).trace (outside payload)) =
      computation.run answer :=
  Protocol.annotation_erasure (layerFrom start index) answer payload outside

/-- The original cached stage with identity to the same retained initial layer's complete model source. -/
abbrev ModelRealization (start : IntegrationLayers.Layer safe 0) (index : Nat) :=
  {model : Integration.Program.Gaussian.Cached.Basic.CachedModel // model = (cachedFrom start).stage index}

/-- Cache the returned layer's exact model readbacks without reconstructing that layer or invoking its source. -/
def ModelRealization.ofLayer {start : IntegrationLayers.Layer safe 0} {index : Nat}
    (actual : Realization start index) : ModelRealization start index :=
  let model := Integration.CertifiedProgram.CachedModel.canonical
    (operations := Integration.Program.Gaussian.Cached.Basic.modelOperations) actual.val.model
  have same : model = (cachedFrom start).stage index :=
    (congrArg (fun layer : IntegrationLayers.Layer safe index =>
      Integration.CertifiedProgram.CachedModel.canonical
        (operations := Integration.Program.Gaussian.Cached.Basic.modelOperations) layer.model)
      actual.property).trans (cachedFrom_stage start index).symm
  ⟨model, same⟩

/-- Cache the complete original stage from its actual returned chronological layer. -/
def model (start : IntegrationLayers.Layer safe 0) (index : Nat) :
    Protocol (Question start) (Reply start) (Except Invalidity (ModelRealization start index)) :=
  (layerFrom start index).map (Except.map ModelRealization.ofLayer)

/-- A successful model realization retains exactly the original stage and all its cached readbacks. -/
private theorem modelRealization_eq {start : IntegrationLayers.Layer safe 0} {index : Nat}
    (actual : ModelRealization start index) : actual = ⟨(cachedFrom start).stage index, rfl⟩ := by
  cases actual with
  | mk model same =>
      cases same
      rfl

/-- Original chronological source replies preserve the complete original cached stage, including model and readbacks. -/
theorem model_value (start : IntegrationLayers.Layer safe 0) (index : Nat) :
    ((model start index).run answer).value = .ok ⟨(cachedFrom start).stage index, rfl⟩ := by
  rewrite [model, Protocol.map_run_value, layerFrom_value]
  exact congrArg Except.ok (modelRealization_eq _)

end Observation

end Purelib.Integration.Algebraic.SquareFactor.IntegrationProgram
