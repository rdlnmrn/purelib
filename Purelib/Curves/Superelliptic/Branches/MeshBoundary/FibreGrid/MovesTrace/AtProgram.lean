module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.Name
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves

/-! # The original starting fibre of a retagged row -/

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

variable {floor ceiling : Rational} {degree : RootDegree}
  {budget : ParameterBudget floor ceiling degree} {depth : Nat}
  {parameters : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
  {first : Column budget depth (parameters Subdivision.Endpoint.first)}
  {last : Column budget depth (parameters Subdivision.Endpoint.last)}
  {grid : FibreGrid budget depth parameters first last} {moves : Moves grid}
  {mix : Fin moves.original.word.val.length} {program : Rational → Canonical}
  (row : RowTrace moves mix program)

include row in
/-- The original floor holds along the pointwise equal retained row program. -/
public theorem atProgram_lower (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    floor ≤ normSq (program time) :=
  (row.parameter_lower time inside).trans_eq (congrArg normSq (row.program_eq time))

/-- The retagged row starts at the same complete original numerical fibre. -/
@[expose] public def atProgramFirst :
    ParameterBudget.Fibre budget program row.atProgram_lower Subdivision.Endpoint.first :=
  ParameterBudget.FibreAt.atValue (row.nodes.get ⟨0, Nat.zero_lt_succ row.targets.length⟩) (program 0)
    (row.program_eq 0) (row.atProgram_lower 0 Subdivision.Endpoint.first.inside)

/-- Read the actual numerical trace at the original affine program.

Both parameter functions agree pointwise. The construction preserves
the original nodes, paid moves and ordered target word.
-/
public def atProgram :
    ParameterBudget.Trace budget program row.atProgram_lower Subdivision.Endpoint.first row.atProgramFirst :=
  ParameterBudget.Trace.atValues row.atProgram_lower row.program_eq Subdivision.Endpoint.first
    (row.nodes.get ⟨0, Nat.zero_lt_succ row.targets.length⟩) row.actual

/-- The retagged numerical source is the complete original source node. -/
public theorem atProgramFirst_data :
    (⟨program 0, row.atProgram_lower 0 Subdivision.Endpoint.first.inside, row.atProgramFirst⟩ :
      (point : Canonical) × PSigma fun paid : floor ≤ normSq point => ParameterBudget.FibreAt budget point paid) =
    ⟨row.program 0, row.parameter_lower 0 Subdivision.Endpoint.first.inside,
      row.nodes.get ⟨0, Nat.zero_lt_succ row.targets.length⟩⟩ :=
  ParameterBudget.FibreAt.atValue_packed_data (row.nodes.get ⟨0, Nat.zero_lt_succ row.targets.length⟩)
    (program 0) (row.program_eq 0) (row.atProgram_lower 0 Subdivision.Endpoint.first.inside)

/-- The actual retagged trace retains the original positive row action. -/
public theorem atProgram_matching (label : Fin degree.value) :
    row.atProgram.matching.forward label = (moves.row mix).forward label :=
  (ParameterBudget.Trace.atValues_matching row.atProgram_lower row.program_eq row.actual label).trans
    (row.matching label)

/-- Read the prepared name at one bounded root label of the retagged trace's actual source fibre. -/
public def atProgramFirstName (label : Fin degree.value) : Named :=
  (row.atProgramFirst.preparedCache label).approximation.val.toNamed

/-- The original source node and its paid parameter, before retagging. -/
@[expose] public def sourceData :
    (point : Canonical) × PSigma fun paid : floor ≤ normSq point => ParameterBudget.FibreAt budget point paid :=
  ⟨row.program 0, row.parameter_lower 0 Subdivision.Endpoint.first.inside,
    row.nodes.get ⟨0, Nat.zero_lt_succ row.targets.length⟩⟩

/-- Equal complete source data give the same prepared name at the original bounded label. -/
public theorem atProgramFirstName_of_data
    (expected : (point : Canonical) × PSigma fun paid : floor ≤ normSq point =>
      ParameterBudget.FibreAt budget point paid)
    (read : row.sourceData = expected) (label : Fin degree.value) :
    row.atProgramFirstName label = (expected.2.2.preparedCache label).approximation.val.toNamed :=
  congrArg (fun data => (data.2.2.preparedCache label).approximation.val.toNamed) (row.atProgramFirst_data.trans read)

/-- Use the same saved row at another pointwise equal parameter program.

Only the proof relating the two programs changes. The actual sampled
parameter function, original word, node fibres and moves are the same
retained values.
-/
@[expose] public def withProgram (other : Rational → Canonical) (same : ∀ time, program time = other time) :
    RowTrace moves mix other :=
  ⟨⟨row.programData.val, fun time => (row.program_eq time).trans (same time)⟩,
    row.parameterLower, row.targetsData, row.nodesData, row.stepsData, row.actualData⟩

/-- The retagged trace reads the same original word tail. -/
public theorem atProgram_targets : row.atProgram.targets = moves.original.word.val.tail :=
  (ParameterBudget.Trace.atValues_targets row.atProgram_lower row.program_eq row.actual).trans
    (row.actual_targets.trans (congrArg List.tail row.word_eq))

/-- The retagged trace ends at the original terminal unit clock. -/
public theorem atProgram_endpoint : row.atProgram.endpoint = Subdivision.Endpoint.last :=
  (ParameterBudget.Trace.atValues_endpoint row.atProgram_lower row.program_eq row.actual).trans row.endpoint_one

/-- Read the original complete prepared terminal fibre at the retagged parameter. -/
@[expose] public def atProgramLast :
    ParameterBudget.Fibre budget program row.atProgram_lower Subdivision.Endpoint.last :=
  row.atProgram.fibreAt Subdivision.Endpoint.last row.atProgram_endpoint

/-- The retagged terminal fibre is the same complete original terminal node, with its displayed scalar point. -/
public theorem atProgramLast_data :
    (⟨program 1, row.atProgram_lower 1 Subdivision.Endpoint.last.inside, row.atProgramLast⟩ :
      (point : Canonical) × PSigma fun paid : floor ≤ normSq point => ParameterBudget.FibreAt budget point paid) =
    ⟨row.program row.actual.endpoint.parameter,
      row.parameter_lower row.actual.endpoint.parameter row.actual.endpoint.inside, row.actual.lastFibre⟩ :=
  (ParameterBudget.Trace.fibreAt_data budget program row.atProgram_lower row.atProgram
    Subdivision.Endpoint.last row.atProgram_endpoint).trans
    (ParameterBudget.Trace.atValues_terminal_data row.atProgram_lower row.program_eq row.actual)

/-- A pointwise program change preserves the prepared source name at the original bounded label. -/
public theorem withProgram_firstName (other : Rational → Canonical) (same : ∀ time, program time = other time)
    (label : Fin degree.value) :
    (row.withProgram other same).atProgramFirstName label = row.atProgramFirstName label :=
  congrArg
    (fun (data : (point : Canonical) × PSigma fun paid : floor ≤ normSq point =>
      ParameterBudget.FibreAt budget point paid) => (data.2.2.preparedCache label).approximation.val.toNamed)
    ((row.withProgram other same).atProgramFirst_data.trans row.atProgramFirst_data.symm)

/-- A pointwise program change preserves the prepared terminal name at the original bounded label. -/
public theorem withProgram_lastName (other : Rational → Canonical) (same : ∀ time, program time = other time)
    (label : Fin degree.value) :
    (((row.withProgram other same).atProgramLast.preparedCache label).approximation.val.toNamed) =
      (row.atProgramLast.preparedCache label).approximation.val.toNamed :=
  congrArg
    (fun (data : (point : Canonical) × PSigma fun paid : floor ≤ normSq point =>
      ParameterBudget.FibreAt budget point paid) => (data.2.2.preparedCache label).approximation.val.toNamed)
    ((row.withProgram other same).atProgramLast_data.trans row.atProgramLast_data.symm)

/-- The source name reads the exact complete first fibre of the retagged row. -/
public theorem atProgramFirstName_eq (label : Fin degree.value) :
    row.atProgramFirstName label = (row.atProgramFirst.preparedCache label).approximation.val.toNamed := by
  unfold atProgramFirstName
  rfl

/-- A selected terminal name compares with the original numerical row's retagged terminal fibre. -/
public def atProgramLast_selected (label : Fin degree.value) (name : Named)
    (selected : row.TerminalName label name) :
    NamedEquivalent name (row.atProgramLast.preparedCache label).approximation.val.toNamed :=
  selected

end ReciprocalChordSampling.HomotopyPayment.FibreGrid.Moves.RowTrace
end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
