module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
public import Purelib.Approximation.Gaussian.Equivalence

/-! # A named root in the original retained row's retagged terminal cache -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors
namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
namespace ReciprocalChordSampling.HomotopyPayment.FibreGrid.Moves.RowTrace

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- A name for the same retagged terminal cache entry at a retained row label.

The total parameter-program equality changes the trace's scalar index.
The exact label continues to refer to the original complete point fibre.
-/
@[expose] public def TerminalName
    {floor ceiling : Rational} {degree : RootDegree} {budget : ParameterBudget floor ceiling degree}
    {depth : Nat} {parameters : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
    {first : Column budget depth (parameters Subdivision.Endpoint.first)}
    {last : Column budget depth (parameters Subdivision.Endpoint.last)}
    {grid : FibreGrid budget depth parameters first last} {moves : Moves grid}
    {mix : Fin moves.original.word.val.length} {program : Rational → Canonical}
    (row : RowTrace moves mix program) (label : Fin degree.value) (name : Named) :=
  let lowerAt time inside := (row.parameter_lower time inside).trans_eq (congrArg normSq (row.program_eq time))
  let mapped := ParameterBudget.Trace.atValues lowerAt row.program_eq Subdivision.Endpoint.first
    (row.nodes.get ⟨0, Nat.zero_lt_succ row.targets.length⟩) row.actual
  let ends : mapped.endpoint = Subdivision.Endpoint.last :=
    (ParameterBudget.Trace.atValues_endpoint lowerAt row.program_eq row.actual).trans row.endpoint_one
  NamedEquivalent name ((mapped.fibreAt Subdivision.Endpoint.last ends).preparedCache label).approximation.val.toNamed

end ReciprocalChordSampling.HomotopyPayment.FibreGrid.Moves.RowTrace
end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
