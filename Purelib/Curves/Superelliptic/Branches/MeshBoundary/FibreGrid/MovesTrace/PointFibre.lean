module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
public import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction

/-!
# Original frames of packed point fibres

Equality of the retained point and fibre determines the original frame
after retagging both fibres to a common parameter.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors
namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
namespace ReciprocalChordSampling.HomotopyPayment.PointFibre

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Retained packed data identify the same original realization after scalar endpoint retagging. -/
public theorem original_of_point_data
    {lower ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget lower ceiling degree} {parameter external : Canonical}
    {paid : lower ≤ normSq parameter}
    (actual : ParameterBudget.FibreAt budget parameter paid)
    (entry : PointFibre budget external)
    (data : (⟨parameter, paid, actual⟩ :
      (point : Canonical) × PSigma fun paid : lower ≤ normSq point =>
        ParameterBudget.FibreAt budget point paid) = entry.data)
    (target : Canonical) (actualRead : parameter = target) (entryRead : entry.point = target)
    (targetPaid : lower ≤ normSq target) :
    (ParameterBudget.FibreAt.atValue actual target actualRead targetPaid).original =
      (entry.atValue target entryRead targetPaid).original := by
  have pointRead : parameter = entry.point := congrArg Sigma.fst data
  cases pointRead
  have fibreRead : actual = entry.fibre := ParameterBudget.FibreAt.eq_of_packed_data actual entry.fibre data
  cases fibreRead
  exact (ParameterBudget.FibreAt.atValue_original entry.fibre target actualRead targetPaid).trans
    (atValue_original entry target entryRead targetPaid).symm

/-- Equal packed point-fibre data read the exact same prepared name at each original index. -/
public theorem preparedName_of_point_data
    {lower ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget lower ceiling degree} {parameter external : Canonical}
    {paid : lower ≤ normSq parameter}
    (actual : ParameterBudget.FibreAt budget parameter paid)
    (entry : PointFibre budget external)
    (data : (⟨parameter, paid, actual⟩ :
      (point : Canonical) × PSigma fun paid : lower ≤ normSq point =>
        ParameterBudget.FibreAt budget point paid) = entry.data)
    (label : Fin degree.value) :
    (actual.preparedCache label).approximation.val.toNamed =
      (entry.fibre.preparedCache label).approximation.val.toNamed := by
  have pointRead : parameter = entry.point := congrArg Sigma.fst data
  cases pointRead
  have fibreRead : actual = entry.fibre := ParameterBudget.FibreAt.eq_of_packed_data actual entry.fibre data
  exact congrArg (fun fibre => (fibre.preparedCache label).approximation.val.toNamed) fibreRead

/-- A retagged trace keeps the selected original name in its actual terminal cache.

The readback uses the same packed terminal data and bounded label. The
forward pointwise retag moves the complete fibre without another classification.
-/
public def atValues_terminalName
    {lower ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget lower ceiling degree} {external : Canonical}
    {parameterAt otherParameterAt : Rational → Canonical}
    {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lower ≤ normSq (parameterAt time)}
    (otherParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lower ≤ normSq (otherParameterAt time))
    (pointRead : ∀ time, parameterAt time = otherParameterAt time)
    {left : Subdivision.Endpoint} {first : ParameterBudget.Fibre budget parameterAt parameterLower left}
    (actual : ParameterBudget.Trace budget parameterAt parameterLower left first)
    (right : Subdivision.Endpoint) (endpoint : actual.endpoint = right)
    (target : PointFibre budget external)
    (owned : (⟨parameterAt actual.endpoint.parameter,
      parameterLower actual.endpoint.parameter actual.endpoint.inside, actual.lastFibre⟩ :
      (point : Canonical) × PSigma fun paid : lower ≤ normSq point => ParameterBudget.FibreAt budget point paid) =
        target.data)
    {name : Named}
    (selected : RootOwnerFrames.NameSelection
      (fun label => (target.fibre.preparedCache label).approximation.val.toNamed) name) :
    let mapped := ParameterBudget.Trace.atValues otherParameterLower pointRead left first actual
    let ends : mapped.endpoint = right :=
      (ParameterBudget.Trace.atValues_endpoint otherParameterLower pointRead actual).trans endpoint
    NamedEquivalent name ((mapped.fibreAt right ends).preparedCache selected.index).approximation.val.toNamed := by
  let mapped := ParameterBudget.Trace.atValues otherParameterLower pointRead left first actual
  have ends : mapped.endpoint = right :=
    (ParameterBudget.Trace.atValues_endpoint otherParameterLower pointRead actual).trans endpoint
  have data := atValues_terminal_data otherParameterLower pointRead actual right endpoint target owned
  exact NamedEquivalent.transport rfl
    (preparedName_of_point_data (mapped.fibreAt right ends) target data selected.index).symm selected.equivalent

end ReciprocalChordSampling.HomotopyPayment.PointFibre
end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
