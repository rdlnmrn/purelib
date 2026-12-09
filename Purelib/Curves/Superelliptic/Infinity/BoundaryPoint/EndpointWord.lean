module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
public import Purelib.Data.List.DependentProduct
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Nat.Positive

/-!
# Point payloads at their original endpoint words

An endpoint transport preserves the same retained point. The dependent
word materializes its supplied point at each ordered target once.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Transport the same point payload along its original endpoint's scalar parameter identity.

Only the two Endpoint values are identified. Original proof irrelevance
handles their unit-interval fields; no prepared root, matching, sample or
normalization constructor is evaluated by the transport.
-/
@[expose] def atParameter {other : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (same : endpoint.parameter = other.parameter) :
    ComponentPoint saved payment source coordinates sheet requested other := by
  have endpoints : endpoint = other := by
    let anchor : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
    have edges := Subdivision.ParameterEdge.eq_of_parameters
      ⟨anchor, endpoint⟩ ⟨anchor, other⟩ ⟨rfl, same⟩
    exact congrArg Subdivision.ParameterEdge.right edges
  exact endpoints ▸ entry

/-- Transporting only the endpoint parameter keeps the actual retained component key. -/
theorem atParameter_component {other : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (same : endpoint.parameter = other.parameter) : (entry.atParameter same).component = entry.component := by
  cases endpoint with
  | mk parameter unit =>
    cases other with
    | mk otherParameter otherUnit =>
      change parameter = otherParameter at same
      cases same
      rfl

/-- Transporting a point payload to its same endpoint keeps that complete cached value. -/
theorem atParameter_self
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    entry.atParameter rfl = entry := by
  cases endpoint with
  | mk _parameter _inside => rfl

/-- Materialize the actual point payloads in their original target-word order.

Each target head is passed directly to the supplied point producer once.
The retained product tail follows the original list tail, without endpoint
search, repeated list indexing or a stored producer in place of values.
-/
@[expose] def entriesOfFn : (targets : List Subdivision.Endpoint) →
    (make : ∀ endpoint, ComponentPoint saved payment source coordinates sheet requested endpoint) →
    List.DependentProduct targets (fun index =>
      ComponentPoint saved payment source coordinates sheet requested (targets.get index))
  | [], _make => PUnit.unit
  | next :: remaining, make =>
      let entry := make next
      let entries := entriesOfFn remaining make
      ⟨entry, entries⟩

/-- The original stored point values at each occurrence of a fixed target word. -/
@[expose] def WordEntries (targets : List Subdivision.Endpoint) :=
  List.DependentProduct targets (fun index =>
    ComponentPoint saved payment source coordinates sheet requested (targets.get index))

/-- Read the saved source's reciprocal lower bound on its actual retained parameter program. -/
theorem parameter_lower
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹) :
    ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time) := by
  intro time inside
  exact (saved.occurrences.reciprocal_lower source inside).trans_eq
    (congrArg normSq (parameter_eq time)).symm

/-- Read the same original source's reciprocal upper bound in its supplied actual q budget. -/
theorem parameter_upper {degree : Nat.Positive.RootDegree}
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹) :
    ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper := by
  intro time inside
  exact (congrArg normSq (parameter_eq time)).trans_le
    ((saved.occurrences.reciprocal_upper source inside).trans_eq budget.upper_eq.symm)

end ComponentPoint

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
