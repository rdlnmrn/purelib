module

public import Purelib.Integration.Algebraic.SquareFactor.UniformRefinement
public import Purelib.Integration.Algebraic.SquareFactor.OwnedCells.Compilation

/-!
# Original mesh-bank compilation from recorded cell caches

The retained mesh bank supplies its original prepared leaf edges in parent
order. Their cell construction records every root and coefficient request.
Assembly splits the actual returned cache at the original mesh boundaries
and retains each original parent, mesh and block without requesting models
again. Its identity law preserves the original parallel compiler's result.
-/

public section

namespace Purelib.Integration.Algebraic.SquareFactor.UniformRefinement.MeshBank

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Computation.Query

namespace Compilation

universe v

variable {polynomial : SquareFactor.GaussianPolynomial} {request : SquareFactor.Request}
  {prepared : SquareFactor.Prepared polynomial request} {segment : PathInput.Segment}
  {data : PathInput.Data prepared segment} {safe : data.Safe}
  {diameter : Coordinate} {depth : Nat}

/-- The actual original mesh-bank expansion with identity to its original compiler and complete parent list. -/
abbrev Realization {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents) :=
  {expansion : Expansion diameter depth parents // expansion = bank.compile}

/-- Assemble the same original child blocks from the actual returned ordered cell cache.

Each split consumes the original first mesh's edge count and the retained
remaining cache. The original mesh and parent indices survive in the named
block constructor, and all root, coefficient and comparison data are reused.
-/
def ofCells : {parents : List (OwnedCells.Cell safe)} → (bank : MeshBank diameter depth parents) →
    OwnedCells.Compilation.Realization bank.edges → Realization bank
  | _, .nil, _ => ⟨.nil, rfl⟩
  | _, .cons head tail, cached =>
      let parts := OwnedCells.Compilation.Realization.split cached
      let headEq := parts.1.property.trans head.compileEdges_edges
      let block := ChildMeshes.Block.ofCells head parts.1.val headEq
      let remaining := ofCells tail parts.2
      have same : Expansion.cons block remaining.val = (MeshBank.cons head tail).compile :=
        (congrArg₂ Expansion.cons (ChildMeshes.Block.ofCells_eq_compile head parts.1.val headEq)
          (remaining.property.trans tail.compile_eq_sequential)).trans
            (MeshBank.compile_eq_sequential (MeshBank.cons head tail)).symm
      ⟨.cons block remaining.val, same⟩

/-- Compile the original mesh bank using the supplied finite cell reader.

The returned expansion consumes the exact ordered cache produced by the
reader. Failure preserves the original cell invalidity and stops before
assembly; no model or prepared edge is reconstructed.
-/
def compileUsing {m : Type 1 → Type v} [Monad m]
    {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents)
    (read : OwnedCells.Compilation.Question bank.edges → m (OwnedCells.Compilation.Reply bank.edges)) :
    m (Except OwnedCells.Compilation.Invalidity (Realization bank)) := do
  let result ← OwnedCells.Compilation.compileUsing bank.edges read
  pure (result.map (ofCells bank))

/-- Record the original retained mesh bank's cell construction and complete expansion result. -/
def compile {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents) :
    Protocol (OwnedCells.Compilation.Question bank.edges) (OwnedCells.Compilation.Reply bank.edges)
      (Except OwnedCells.Compilation.Invalidity (Realization bank)) :=
  compileUsing bank Protocol.query

/-- The original source reads the actual retained mesh bank's edge list at each displayed cell position. -/
def answer {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents) :
    OwnedCells.Compilation.Question bank.edges → OwnedCells.Compilation.Reply bank.edges :=
  OwnedCells.Compilation.answer

/-- A successful realization retains exactly the original complete compiled expansion. -/
private theorem realization_eq {parents : List (OwnedCells.Cell safe)} {bank : MeshBank diameter depth parents}
    (actual : Realization bank) : actual = ⟨bank.compile, rfl⟩ := by
  cases actual with
  | mk expansion same =>
      cases same
      rfl

/-- Pointwise original cell replies retain the same complete compiled mesh-bank expansion. -/
theorem compileUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents)
    (read : OwnedCells.Compilation.Question bank.edges → m (OwnedCells.Compilation.Reply bank.edges))
    (correct : ∀ question, laws.Holds (read question) (answer bank question)) :
    laws.Holds (compileUsing bank read) (.ok ⟨bank.compile, rfl⟩) := by
  change laws.Holds (OwnedCells.Compilation.compileUsing bank.edges read >>= fun result =>
    pure (result.map (ofCells bank))) _
  apply laws.bind (OwnedCells.Compilation.compileUsing_returns laws bank.edges read correct)
  have same := realization_eq (ofCells bank ⟨OwnedCells.compileEdges bank.edges, rfl⟩)
  change laws.Holds
    (pure (Except.ok (ε := OwnedCells.Compilation.Invalidity)
      (ofCells bank ⟨OwnedCells.compileEdges bank.edges, rfl⟩))) _
  rewrite [same]
  exact laws.pure _

/-- Original displayed cell replies preserve the original complete compiled mesh-bank expansion. -/
theorem compile_value {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents) :
    ((compile bank).run (answer bank)).value = .ok ⟨bank.compile, rfl⟩ :=
  compileUsing_returns (Protocol.Returns.ofRun (answer bank)) bank Protocol.query (fun _ => rfl)

/-- Whole bank compilation preserves the original expansion and each reached cell callback in parent order. -/
theorem compile_execution {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents) :
    (compile bank).run (answer bank) = ⟨.ok ⟨bank.compile, rfl⟩, ((compile bank).run (answer bank)).trace⟩ :=
  Basic.Execution.ext (compile_value bank) rfl

/-- Replay consumes the same saved cell caches and reconstructs the original bank without source callbacks. -/
theorem compile_replay {parents : List (OwnedCells.Cell safe)} (bank : MeshBank diameter depth parents) :
    (compile bank).replayExact ((compile bank).run (answer bank)).trace = .ok (.ok ⟨bank.compile, rfl⟩) :=
  ((compile bank).replayExact_run _).trans (congrArg Except.ok (compile_value bank))

/-- Changes outside reached bank requests preserve the whole original expansion and ordered source trace. -/
theorem payload_erasure {Payload : Type} {parents : List (OwnedCells.Cell safe)}
    (bank : MeshBank diameter depth parents) (payload : Payload)
    (outside : Payload → OwnedCells.Compilation.Question bank.edges → OwnedCells.Compilation.Reply bank.edges) :
    (compile bank).run (Boundary.Trace.overlay ((compile bank).run (answer bank)).trace (outside payload)) =
      (compile bank).run (answer bank) :=
  Protocol.annotation_erasure (compile bank) (answer bank) payload outside

end Compilation

end Purelib.Integration.Algebraic.SquareFactor.UniformRefinement.MeshBank
