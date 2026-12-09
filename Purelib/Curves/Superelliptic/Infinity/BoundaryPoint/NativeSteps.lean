module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

/-!
# Native steps on a retained boundary point word

Each step keeps the actual edge move and points from the same trace.
The component and index readbacks follow the original word and its
stored step tails.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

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

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}

/-- Every original point of the same word has the anchor's actual component key. -/
@[expose] public def WordComponents
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩) :
    (current : Subdivision.Endpoint) →
    ComponentPoint saved payment source coordinates sheet requested current →
    (targets : List Subdivision.Endpoint) →
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets → Prop
  | _current, entry, [], _entries => entry.component = anchor.component
  | _current, entry, _next :: remaining, entries =>
      entry.component = anchor.component ∧ WordComponents anchor _ entries.1 remaining entries.2

/-- Read the actual current component equality from the same retained word. -/
public theorem wordComponents_first
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    (targets : List Subdivision.Endpoint)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (same : WordComponents anchor current entry targets entries) : entry.component = anchor.component := by
  cases targets with
  | nil => exact same
  | cons => exact same.1

/-- Transport only the word index of its original component equations. -/
public theorem castWord_components
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    {first last : List Subdivision.Endpoint} (same : first = last)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) first)
    (components : WordComponents anchor current entry first entries) :
    WordComponents anchor current entry last (castWord same entries) := by
  cases same
  exact components

/-- Native-index payments for the actual moves of one already retained trace.

Each head retains its candidate quotient tail and physical named comparison.
The same trace's next fibre and the same stored Point become the tail's
source; no trace, move, point bank or selection is constructed here.
-/
@[expose] public def NativeSteps
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time)) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets → Type _
  | _current, _entry, _fibre, .nil _ _, _entries => PUnit
  | _current, entry, fibre, .cons next nextFibre _ordered _small move remaining, entries =>
      NativeStep anchor degree degree_eq entry entries.1 budget parameterAt parameterLower fibre nextFibre move ×
        NativeSteps anchor degree degree_eq budget parameterAt parameterLower
          next entries.1 nextFibre remaining entries.2

/-- Read only the final original point's native index along the same stored point spine. -/
public def finalNativeIndex
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree) :
    (current : Subdivision.Endpoint) →
    ComponentPoint saved payment source coordinates sheet requested current →
    (targets : List Subdivision.Endpoint) →
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets →
      Fin degree.value
  | _current, entry, [], _entries =>
      entry.nativeIndex degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
  | _current, _entry, next :: remaining, entries =>
      finalNativeIndex anchor degree degree_eq next entries.1 remaining entries.2

/-- The same retained edge payments identify the trace's composed native-index map.

The proof uses the original matching-cons readback and each actual row's
computed native equation. It does not replace that row by component equality.
-/
public theorem nativeSteps_forward
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time)) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    NativeSteps anchor degree degree_eq budget parameterAt parameterLower current entry fibre trace entries →
    trace.matching.forward (entry.nativeIndex degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)) =
      finalNativeIndex anchor degree degree_eq current entry trace.targets entries
  | current, entry, fibre, .nil _ _, _entries, _steps =>
      ParameterBudget.Trace.matching_nil current fibre _
  | current, entry, fibre, .cons next nextFibre ordered small move remaining, entries, steps => by
      have nextIndex := steps.1.target_eq.symm.trans steps.1.native_eq
      exact (ParameterBudget.Trace.matching_cons next nextFibre ordered small move remaining
        (entry.nativeIndex degree ((entry.roots.degree_eq anchor.roots).trans degree_eq))).trans
        ((congrArg remaining.matching.forward nextIndex).trans
          (nativeSteps_forward anchor degree degree_eq budget parameterAt parameterLower next entries.1 nextFibre
            remaining entries.2 steps.2))

/-- Transporting only a stored word leaves its final physical native index unchanged. -/
public theorem finalNativeIndex_cast
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    {first last : List Subdivision.Endpoint} (same : first = last)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) first) :
    finalNativeIndex anchor degree degree_eq current entry last (castWord same entries) =
      finalNativeIndex anchor degree degree_eq current entry first entries := by
  cases same
  rfl

/-- The final native-index readback of a nonempty materialized point word is its same final callback value. -/
public theorem finalNativeIndex_ofFn
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (targets : List Subdivision.Endpoint) →
    (make : ∀ endpoint, ComponentPoint saved payment source coordinates sheet requested endpoint) →
    targets ≠ [] →
    finalNativeIndex anchor degree degree_eq current entry targets (entriesOfFn targets make) =
      (make (Subdivision.finalTarget current targets)).nativeIndex degree
        (((make (Subdivision.finalTarget current targets)).roots.degree_eq anchor.roots).trans degree_eq)
  | _current, _entry, [], _make, nonempty => False.elim (nonempty rfl)
  | _current, _entry, [_next], _make, _nonempty => rfl
  | _current, _entry, next :: after :: remaining, make, _nonempty =>
      finalNativeIndex_ofFn anchor degree degree_eq next (make next) (after :: remaining) make
        (by intro empty; cases empty)

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
