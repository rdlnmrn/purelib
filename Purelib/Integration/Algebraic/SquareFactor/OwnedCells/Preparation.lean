module

public import Purelib.Integration.Algebraic.SquareFactor.OwnedCells.Compilation
public import Purelib.Integration.Algebraic.SquareFactor.PathContinuation.Observation

/-!
# Original prepared runs from recorded mesh and cell construction

The mesh receipt carries the actual original isolated owner and prepared
subdivision. Subsequent cell requests carry that same cached mesh; the
source reads its retained edges instead of selecting another mesh. The
returned compiled run consumes the exact certified cell models and preserves
all original path, sheet, resolution and subdivision identities.
-/

public section

namespace Purelib.Integration.Algebraic.SquareFactor.OwnedCells

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Computation.Query

namespace Preparation

universe v

variable {polynomial : SquareFactor.GaussianPolynomial} {request : SquareFactor.Request}
  {prepared : SquareFactor.Prepared polynomial request} {segment : PathInput.Segment}
  {data : PathInput.Data prepared segment}

/-- The exact original selected mesh and its retained construction identity. -/
abbrev Mesh (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat) :=
  PathContinuation.Observation.RetainedMesh safe sheet diameter positive minimum

set_option genInjectivity false in
/-- An original isolation/preparation request or a cell request on the actual retained prepared mesh. -/
inductive Question (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) where
  /-- Request the original sheet isolation or same-owner mesh preparation. -/ | prepare
      (question : PathContinuation.Observation.Question safe sheet)
  /-- Request one actual original edge value from this retained prepared mesh. -/ | cell
      (mesh : Mesh safe sheet diameter positive minimum) (question : Compilation.Question (edges mesh.val.run))

/-- Compare stages and original cell positions using retained mesh identity instead of comparing source callbacks. -/
instance {safe : data.Safe} {sheet : Fin 2} {diameter : Coordinate} {positive : 0 < diameter} {minimum : Nat} :
    DecidableEq (Question safe sheet diameter positive minimum) := fun left right =>
  match left, right with
  | .prepare question, .prepare other =>
      if same : question = other then .isTrue (congrArg Question.prepare same)
      else .isFalse (fun equal => by cases equal; exact same rfl)
  | .cell ⟨mesh, meshEq⟩ question, .cell ⟨other, otherEq⟩ otherQuestion => by
      cases meshEq
      cases otherEq
      exact if same : question = otherQuestion then
        .isTrue (congrArg (Question.cell ⟨_, rfl⟩) same)
      else .isFalse (fun equal => by cases equal; exact same rfl)
  | .prepare _, .cell _ _ => .isFalse (fun equal => by cases equal)
  | .cell _ _, .prepare _ => .isFalse (fun equal => by cases equal)

set_option genInjectivity false in
/-- The complete original preparation reply or an owned cell reply from its exact cached mesh. -/
inductive Reply (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) where
  /-- Retain the actual initial owner or original selected mesh. -/ | prepare
      (reply : PathContinuation.Observation.Reply safe sheet diameter positive minimum)
  /-- Retain the actual cached mesh with the cell reply at its original position. -/ | cell
      (mesh : Mesh safe sheet diameter positive minimum) (reply : Compilation.Reply (edges mesh.val.run))

set_option genInjectivity false in
/-- A reply has the wrong construction stage or violates an actual original preparation or cell request. -/
inductive Invalidity : Type 1 where
  /-- Preparation received a cell reply instead of its original owner or mesh. -/ | expectedPreparation
  /-- Cell compilation received an owner or mesh reply. -/ | expectedCell
  /-- Retain the original preparation boundary's exact invalidity. -/ | preparation
      (invalid : PathContinuation.Observation.Invalidity)
  /-- Retain the original ordered cell boundary's exact invalidity and position. -/ | cell
      (invalid : Compilation.Invalidity)

/-- The actual original compiled run with identity to its complete sheet and resolution request. -/
abbrev Realization (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :=
  {run : CompiledRun safe sheet diameter positive minimum // run = OwnedCells.compile sheet diameter positive minimum}

/-- Execute preparation or evaluate the actual retained mesh's edge, without selecting another mesh for a cell call. -/
def answer (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat) :
    Question safe sheet diameter positive minimum → Reply safe sheet diameter positive minimum
  | .prepare question => .prepare (PathContinuation.Observation.answer safe sheet diameter positive minimum question)
  | .cell mesh question => .cell mesh (Compilation.answer question)

/-- Two retained meshes have the same original nominal owner and complete cached data. -/
private theorem mesh_eq {safe : data.Safe} {sheet : Fin 2} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} (first second : Mesh safe sheet diameter positive minimum) :
    first = second := by
  cases first with
  | mk first firstEq =>
      cases second with
      | mk second secondEq =>
          cases firstEq
          cases secondEq
          rfl

/-- Forward the actual preparation request and reject a reply from the cell-construction stage. -/
private def preparationHandler {m : Type 1 → Type v} [Monad m]
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum))
    (question : PathContinuation.Observation.Question safe sheet) :
    ExceptT Invalidity m (PathContinuation.Observation.Reply safe sheet diameter positive minimum) :=
  ExceptT.mk ((fun reply => match reply with
    | .prepare actual => .ok actual
    | .cell _ _ => .error .expectedPreparation) <$> read (.prepare question))

/-- Forward a cell request on the exact returned mesh, transporting only its retained ownership index. -/
private def cellHandler {m : Type 1 → Type v} [Monad m]
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum))
    (mesh : Mesh safe sheet diameter positive minimum) (question : Compilation.Question (edges mesh.val.run)) :
    ExceptT Invalidity m (Compilation.Reply (edges mesh.val.run)) :=
  ExceptT.mk ((fun reply => match reply with
    | .prepare _ => .error .expectedCell
    | .cell retained actual => .ok (mesh_eq retained mesh ▸ actual)) <$> read (.cell mesh question))

/-- Preserve a preparation failure or the same selected mesh while translating its original invalidity. -/
private def receiveMesh {safe : data.Safe} {sheet : Fin 2} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} :
    Except Invalidity (Except PathContinuation.Observation.Invalidity
      (Mesh safe sheet diameter positive minimum)) → Except Invalidity (Mesh safe sheet diameter positive minimum)
  | .error invalid => .error invalid
  | .ok actual => actual.mapError Invalidity.preparation

/-- Retain the same isolated owner and selected mesh through finite checked forwarding. -/
private def meshUsing {m : Type 1 → Type v} [Monad m]
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum)) :
    m (Except Invalidity (Mesh safe sheet diameter positive minimum)) :=
  receiveMesh <$> (PathContinuation.Observation.retainedUsing safe sheet diameter positive minimum
        (preparationHandler safe sheet diameter positive minimum read)).run

/-- Assemble the original compiled run from its exact retained mesh and already compiled cells. -/
private def assemble {safe : data.Safe} {sheet : Fin 2} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} (mesh : Mesh safe sheet diameter positive minimum)
    (cells : Compilation.Realization (edges mesh.val.run)) : Realization safe sheet diameter positive minimum :=
  let cellsEq := cells.property.trans (compileEdges_edges mesh.val.run)
  ⟨CompiledRun.ofMeshCells mesh.val mesh.property cells.val cellsEq,
    CompiledRun.ofMeshCells_eq_compile mesh.val mesh.property cells.val cellsEq⟩

/-- Validate the compiled-cell outcome and retain its exact original prepared-run cache. -/
private def receiveCells {safe : data.Safe} {sheet : Fin 2} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} (mesh : Mesh safe sheet diameter positive minimum) :
    Except Invalidity (Except Compilation.Invalidity (Compilation.Realization (edges mesh.val.run))) →
      Except Invalidity (Realization safe sheet diameter positive minimum)
  | .error invalid => .error invalid
  | .ok (.error invalid) => .error (.cell invalid)
  | .ok (.ok cells) => .ok (assemble mesh cells)

/-- Compile the returned mesh's cells and assemble the original run from their actual caches. -/
private def cellsUsing {m : Type 1 → Type v} [Monad m]
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum))
    (mesh : Mesh safe sheet diameter positive minimum) :
    m (Except Invalidity (Realization safe sheet diameter positive minimum)) :=
  receiveCells mesh <$> (Compilation.compileUsing (edges mesh.val.run)
    (cellHandler safe sheet diameter positive minimum read mesh)).run

/-- Construct the original whole run through finite procedures, consuming its returned mesh and cell caches. -/
def compileUsing {m : Type 1 → Type v} [Monad m]
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum)) :
    m (Except Invalidity (Realization safe sheet diameter positive minimum)) := do
  let result ← meshUsing safe sheet diameter positive minimum read
  match result with
  | .error invalid => pure (.error invalid)
  | .ok mesh => cellsUsing safe sheet diameter positive minimum read mesh

/-- A successful whole-run realization retains exactly its original compiled run and ownership certificate. -/
private theorem realization_eq {safe : data.Safe} {sheet : Fin 2} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} (actual : Realization safe sheet diameter positive minimum) :
    actual = ⟨OwnedCells.compile sheet diameter positive minimum, rfl⟩ := by
  cases actual with
  | mk run same =>
      cases same
      rfl

/-- Correct supplied mesh replies retain the original selected mesh without repeating selection. -/
private theorem meshUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum))
    (correct : ∀ question, laws.Holds (read question) (answer safe sheet diameter positive minimum question)) :
    laws.Holds (meshUsing safe sheet diameter positive minimum read)
      (.ok ⟨PathContinuation.selectMesh safe sheet diameter positive minimum, rfl⟩) := by
  have before := PathContinuation.Observation.retainedUsing_returns (laws.exceptT Invalidity)
    safe sheet diameter positive minimum (preparationHandler safe sheet diameter positive minimum read)
    (fun question => laws.map _ (correct (.prepare question)))
  exact laws.map receiveMesh before

/-- Correct supplied cell replies assemble the exact original run from the same returned mesh. -/
private theorem cellsUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum))
    (correct : ∀ question, laws.Holds (read question) (answer safe sheet diameter positive minimum question))
    (mesh : Mesh safe sheet diameter positive minimum) :
    laws.Holds (cellsUsing safe sheet diameter positive minimum read mesh)
      (.ok ⟨OwnedCells.compile sheet diameter positive minimum, rfl⟩) := by
  unfold cellsUsing
  have before := Compilation.compileUsing_returns (laws.exceptT Invalidity) (edges mesh.val.run)
    (cellHandler safe sheet diameter positive minimum read mesh)
    (fun question => laws.map _ (correct (.cell mesh question)))
  have after := laws.map (receiveCells mesh) before
  change laws.Holds _ (Except.ok (ε := Invalidity) (assemble mesh ⟨compileEdges (edges mesh.val.run), rfl⟩)) at after
  rewrite [realization_eq (assemble mesh ⟨compileEdges (edges mesh.val.run), rfl⟩)] at after
  exact after

/-- Canonical callback replies preserve the complete original whole-run cache through each forwarding layer. -/
theorem compileUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat)
    (read : Question safe sheet diameter positive minimum → m (Reply safe sheet diameter positive minimum))
    (correct : ∀ question, laws.Holds (read question) (answer safe sheet diameter positive minimum question)) :
    laws.Holds (compileUsing safe sheet diameter positive minimum read)
      (.ok ⟨OwnedCells.compile sheet diameter positive minimum, rfl⟩) := by
  unfold compileUsing
  apply laws.bind (meshUsing_returns laws safe sheet diameter positive minimum read correct)
  exact cellsUsing_returns laws safe sheet diameter positive minimum read correct _

/-- Record the original preparation and compilation in one chronological source trace. -/
def compile (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate) (positive : 0 < diameter) (minimum : Nat) :
    Protocol (Question safe sheet diameter positive minimum) (Reply safe sheet diameter positive minimum)
      (Except Invalidity (Realization safe sheet diameter positive minimum)) :=
  compileUsing safe sheet diameter positive minimum Protocol.query

/-- Original replies retain the exact original compiled run and its complete construction identity. -/
theorem compile_value (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    ((compile safe sheet diameter positive minimum).run (answer safe sheet diameter positive minimum)).value =
      .ok ⟨OwnedCells.compile sheet diameter positive minimum, rfl⟩ :=
  compileUsing_returns (Protocol.Returns.ofRun _) safe sheet diameter positive minimum Protocol.query (fun _ => rfl)

/-- Whole-run compilation retains the exact original result and every reached preparation and cell callback. -/
theorem compile_execution (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    let computation := compile safe sheet diameter positive minimum
    let oracle := answer safe sheet diameter positive minimum
    computation.run oracle =
      ⟨.ok ⟨OwnedCells.compile sheet diameter positive minimum, rfl⟩, (computation.run oracle).trace⟩ :=
  Basic.Execution.ext (compile_value safe sheet diameter positive minimum) rfl

/-- Replay consumes the same cached mesh and cell replies without calling their original source operations. -/
theorem compile_replay (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    let computation := compile safe sheet diameter positive minimum
    let oracle := answer safe sheet diameter positive minimum
    computation.replayExact (computation.run oracle).trace =
      .ok (.ok ⟨OwnedCells.compile sheet diameter positive minimum, rfl⟩) :=
  ((compile safe sheet diameter positive minimum).replayExact_run _).trans
    (congrArg Except.ok (compile_value safe sheet diameter positive minimum))

/-- Outside-request changes preserve the entire original prepared run and its ordered mesh and cell trace. -/
theorem payload_erasure {Payload : Type} (safe : data.Safe) (sheet : Fin 2) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) (payload : Payload)
    (outside : Payload → Question safe sheet diameter positive minimum → Reply safe sheet diameter positive minimum) :
    let computation := compile safe sheet diameter positive minimum
    let oracle := answer safe sheet diameter positive minimum
    computation.run (Boundary.Trace.overlay (computation.run oracle).trace (outside payload)) =
      computation.run oracle :=
  Protocol.annotation_erasure (compile safe sheet diameter positive minimum)
    (answer safe sheet diameter positive minimum) payload outside

end Preparation

end Purelib.Integration.Algebraic.SquareFactor.OwnedCells
