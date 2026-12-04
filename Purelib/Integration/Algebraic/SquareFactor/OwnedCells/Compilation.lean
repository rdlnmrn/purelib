module

public import Purelib.Integration.Algebraic.SquareFactor.OwnedCells.Observation
import Purelib.Data.List.Append

/-!
# Ordered cell compilation with displayed original source requests

Every request retains its position in the original prepared edge list.
Compilation consumes each original cell handler and its certified model
once, then uses the named cached-cell constructor. A wrong-position or
invalid cell reply stops before any later edge is evaluated.
-/

public section

namespace Purelib.Integration.Algebraic.SquareFactor.OwnedCells

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Computation.Query

namespace Compilation

universe u v w

variable {polynomial : SquareFactor.GaussianPolynomial} {request : SquareFactor.Request}
  {prepared : SquareFactor.Prepared polynomial request} {segment : PathInput.Segment}
  {data : PathInput.Data prepared segment} {safe : data.Safe}

set_option genInjectivity false in
/-- A source request at an exact retained position in the original prepared edge list. -/
inductive Question : List (Edge safe) → Type where
  /-- Request the current original edge's root or polynomial value. -/ | first {edge remaining}
      (question : Edge.Observation.Question) : Question (edge :: remaining)
  /-- Request an original later edge without changing its retained list owner. -/ | later {edge remaining}
      (question : Question remaining) : Question (edge :: remaining)

/-- Compare retained positions and operations without comparing prepared owners or callbacks. -/
@[expose] def decideQuestion {edges : List (Edge safe)} (left right : Question edges) : Decidable (left = right) :=
  match left, right with
  | .first question, .first other =>
      if same : question = other then .isTrue (congrArg Question.first same)
      else .isFalse (fun equal => by cases equal; exact same rfl)
  | .later question, .later other =>
      match decideQuestion question other with
      | .isTrue same => .isTrue (congrArg Question.later same)
      | .isFalse different => .isFalse (fun equal => by cases equal; exact different rfl)
  | .first _, .later _ => .isFalse (fun equal => by cases equal)
  | .later _, .first _ => .isFalse (fun equal => by cases equal)

/-- Retained cell questions have executable position and operation equality. -/
instance {edges : List (Edge safe)} : DecidableEq (Question edges) := decideQuestion

set_option genInjectivity false in
/-- A certified original cell reply at its exact retained edge-list position. -/
inductive Reply : List (Edge safe) → Type 1 where
  /-- Retain the current original edge's complete root or polynomial reading. -/ | first {edge remaining}
      (reply : Edge.Observation.Reply edge) : Reply (edge :: remaining)
  /-- Retain a later edge's same nominal reply and ownership. -/ | later {edge remaining}
      (reply : Reply remaining) : Reply (edge :: remaining)

set_option genInjectivity false in
/-- A reply has the wrong retained position or violates an original cell request. -/
inductive Invalidity where
  /-- A current-edge request received a later-edge reply. -/ | expectedFirst
  /-- A later-edge request received a current-edge reply. -/ | expectedLater
  /-- The current cell's original checking boundary rejected its reply. -/ | cell
      (invalid : Edge.Observation.Invalidity)
  /-- Retain the actual invalidity in the original list's later part. -/ | later (invalid : Invalidity)

/-- Ordered cached cells with identity to compilation of their exact original retained edges. -/
abbrev Realization (edges : List (Edge safe)) :=
  {cells : List (Cell safe) // cells = compileEdges edges}

namespace Realization

/-- Split the actual cached cells at the original first edge-list length, preserving both compilation identities.

The operation takes and drops the same retained cell list. Every cell model
and prepared owner is reused; neither original edge compilation is executed
to construct the returned caches or determine the split position.
-/
@[expose] def split {first second : List (Edge safe)} (actual : Realization (first ++ second)) :
    Realization first × Realization second :=
  let head := actual.val.take first.length
  let tail := actual.val.drop first.length
  have headEq : head = compileEdges first := by
    dsimp only [head]
    rewrite [actual.property, compileEdges_append, ← compileEdges_length first,
      Data.List.Append.take_length_append]
    rfl
  have tailEq : tail = compileEdges second := by
    dsimp only [tail]
    rewrite [actual.property, compileEdges_append, ← compileEdges_length first,
      Data.List.Append.drop_length_append]
    rfl
  (⟨head, headEq⟩, ⟨tail, tailEq⟩)

end Realization

/-- Execute the original cell callback at the exact displayed retained position. -/
@[expose] def answer : {edges : List (Edge safe)} → Question edges → Reply edges
  | _ :: _, .first question => .first (Edge.Observation.answer _ question)
  | _ :: _, .later question => .later (answer question)

/-- Assemble the cached current cell and already compiled tail with their original defining identities. -/
private def prepend (edge : Edge safe) (remaining : List (Edge safe))
    (head : Edge.Observation.Realization edge) (tail : Realization remaining) : Realization (edge :: remaining) :=
  ⟨Cell.ofModel edge head.val head.property :: tail.val,
    congrArg₂ List.cons (Cell.ofModel_eq_compileEdge edge head.val head.property) tail.property⟩

/-- Compile every retained edge through finite monadic source requests in its original order.

A wrong-position reply stops the current forwarding boundary. Original cell
invalidity is retained under its exact list position, and each successful
cell is assembled from the actual cached model before compiling the tail.
-/
def compileUsing {m : Type 1 → Type v} [Monad m] : (edges : List (Edge safe)) →
    (Question edges → m (Reply edges)) → m (Except Invalidity (Realization edges))
  | [], _ => pure (.ok ⟨[], rfl⟩)
  | edge :: remaining, read =>
      let firstRead : Edge.Observation.Question → ExceptT Invalidity m (Edge.Observation.Reply edge) :=
        fun question => ExceptT.mk ((fun reply => match reply with
          | .first cached => .ok cached
          | .later _ => .error .expectedFirst) <$> read (.first question))
      (Edge.Observation.modelUsing edge firstRead).run >>= fun result =>
        match result with
        | .error invalid => pure (.error invalid)
        | .ok (.error invalid) => pure (.error (.cell invalid))
        | .ok (.ok head) =>
            let laterRead : Question remaining → ExceptT Invalidity m (Reply remaining) :=
              fun question => ExceptT.mk ((fun reply => match reply with
                | .first _ => .error .expectedLater
                | .later cached => .ok cached) <$> read (.later question))
            (compileUsing remaining laterRead).run >>= fun result =>
              match result with
              | .error invalid => pure (.error invalid)
              | .ok (.error invalid) => pure (.error (.later invalid))
              | .ok (.ok tail) => pure (.ok (prepend edge remaining head tail))

/-- Compile the original ordered cells with every root and polynomial reading recorded. -/
def compile (edges : List (Edge safe)) :
    Protocol (Question edges) (Reply edges) (Except Invalidity (Realization edges)) :=
  compileUsing edges Protocol.query

/-- A successful realization retains exactly the original cached ordered cell list. -/
private theorem realization_eq {edges : List (Edge safe)} (actual : Realization edges) :
    actual = ⟨compileEdges edges, rfl⟩ := by
  cases actual with
  | mk cells same =>
      cases same
      rfl

/-- Canonical replies through any monadic success interpretation retain the exact original compiled cells. -/
theorem compileUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m) :
    (edges : List (Edge safe)) → (read : Question edges → m (Reply edges)) →
    (∀ question, laws.Holds (read question) (answer question)) →
    laws.Holds (compileUsing edges read) (.ok ⟨compileEdges edges, rfl⟩)
  | [], _, _ => laws.pure (Except.ok (ε := Invalidity) (⟨[], rfl⟩ : Realization []))
  | edge :: remaining, read, correct => by
      let firstRead : Edge.Observation.Question → ExceptT Invalidity m (Edge.Observation.Reply edge) :=
        fun question => ExceptT.mk ((fun reply => match reply with
          | .first cached => .ok cached
          | .later _ => .error .expectedFirst) <$> read (.first question))
      have firstCorrect : ∀ question,
          (laws.exceptT Invalidity).Holds (firstRead question) (Edge.Observation.answer edge question) :=
        fun question => laws.map (fun (reply : Reply (edge :: remaining)) => (match reply with
          | .first cached => .ok cached
          | .later _ => .error .expectedFirst : Except Invalidity (Edge.Observation.Reply edge)))
          (correct (.first question))
      have first := Edge.Observation.modelUsing_returns (laws.exceptT Invalidity) edge firstRead firstCorrect
      apply laws.bind first
      let laterRead : Question remaining → ExceptT Invalidity m (Reply remaining) :=
        fun question => ExceptT.mk ((fun reply => match reply with
          | .first _ => .error .expectedLater
          | .later cached => .ok cached) <$> read (.later question))
      have laterCorrect : ∀ question,
          (laws.exceptT Invalidity).Holds (laterRead question) (answer question) :=
        fun question => laws.map (fun (reply : Reply (edge :: remaining)) => (match reply with
          | .first _ => .error .expectedLater
          | .later cached => .ok cached : Except Invalidity (Reply remaining))) (correct (.later question))
      have later := compileUsing_returns (laws.exceptT Invalidity) remaining laterRead laterCorrect
      apply laws.bind later
      exact (congrArg (Except.ok (ε := Invalidity)) (realization_eq
        (prepend edge remaining ⟨edge.model, rfl⟩ ⟨compileEdges remaining, rfl⟩))) ▸
          laws.pure (Except.ok (ε := Invalidity)
            (prepend edge remaining ⟨edge.model, rfl⟩ ⟨compileEdges remaining, rfl⟩))

/-- Original callback replies preserve the complete original ordered compiled-cell result. -/
theorem compile_value (edges : List (Edge safe)) :
    ((compile edges).run answer).value = .ok ⟨compileEdges edges, rfl⟩ :=
  compileUsing_returns (Protocol.Returns.ofRun answer) edges Protocol.query (fun _ => rfl)

/-- Correct checked forwarding preserves the original compiled cells in a larger protocol. -/
theorem compileUsing_checked_value {OuterQuestion : Type u} {OuterReply : Type w} {Error : Type 1}
    (edges : List (Edge safe))
    (read : Question edges → ExceptT Error (Protocol OuterQuestion OuterReply) (Reply edges))
    (oracle : OuterQuestion → OuterReply)
    (correct : ∀ question, ((read question).run.run oracle).value = .ok (answer question)) :
    ((compileUsing edges read).run.run oracle).value = .ok (.ok ⟨compileEdges edges, rfl⟩) :=
  compileUsing_returns ((Protocol.Returns.ofRun oracle).exceptT Error) edges read correct

/-- The whole compilation retains the original cells and every actual ordered callback receipt. -/
theorem compile_execution (edges : List (Edge safe)) :
    (compile edges).run answer = ⟨.ok ⟨compileEdges edges, rfl⟩, ((compile edges).run answer).trace⟩ :=
  Basic.Execution.ext (compile_value edges) rfl

/-- Replay returns the same cached original cells without requesting any root or polynomial value. -/
theorem compile_replay (edges : List (Edge safe)) :
    (compile edges).replayExact ((compile edges).run answer).trace = .ok (.ok ⟨compileEdges edges, rfl⟩) :=
  ((compile edges).replayExact_run answer).trans (congrArg Except.ok (compile_value edges))

/-- Changes outside the reached original edge requests preserve the complete compiled cells and ordered trace. -/
theorem payload_erasure {Payload : Type} (edges : List (Edge safe)) (payload : Payload)
    (outside : Payload → Question edges → Reply edges) :
    let computation := compile edges
    computation.run (Boundary.Trace.overlay (computation.run answer).trace (outside payload)) =
      computation.run answer :=
  Protocol.annotation_erasure (compile edges) answer payload outside

end Compilation

end Purelib.Integration.Algebraic.SquareFactor.OwnedCells
