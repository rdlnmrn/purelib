module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Normalization
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.Sampling
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction
import Purelib.Data.List.DependentProduct
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Paired normalization payments for retained boundary points

The original endpoint word retains one normalization payment per supplied
point. Each consecutive pair consumes those same points and payments in
order and stores their component equality.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentComparison

/-- Two actual finite normalization requests with their exact component-key equality.

The four supplied geometric programs retain both request channels. Their
common raw start, independent unit starts and displayed squared tolerance
index the original Comparison values. The subtype adds only equality of
the supplied component keys, without changing either request or program.
-/
@[expose] def Requests {count : Nat}
    (firstNormalized firstPower lastNormalized lastPower : GeometricApproximation)
    (rawStart firstUnitStart lastUnitStart : Nat) (target : Rational)
    (firstComponent lastComponent : Fin count) : Type :=
  {_comparisons :
      Comparison firstNormalized.toApproximation firstPower.toApproximation rawStart firstUnitStart target ×
      Comparison lastNormalized.toApproximation lastPower.toApproximation rawStart lastUnitStart target //
    firstComponent = lastComponent}

end ComponentComparison

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {powers : LeadingPowers charts} {movement : PowerPayments powers movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

/-- The original component point payload at each bounded occurrence of the supplied endpoint word.

The existing dependent product stores actual values in list order. Its
lookups do not retain or rerun a point producer, and repeated occurrences
are not discarded through equality of their numerical coordinates.
-/
@[expose] def PointEntries (targets : List Subdivision.Endpoint) : Type _ :=
  List.DependentProduct targets (fun index =>
    ComponentPoint saved payment source coordinates sheet requested (targets.get index))

/-- The actual original dyadic target list, retained once with its same source-stage readback. -/
@[expose] def TargetWord
    (sampling : ComponentSampling saved powers source coordinates sheet initial) :=
  {targets : List Subdivision.Endpoint // targets = Subdivision.dyadicTargets sampling.stage
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩}

/-- The original signed component point at the end of the same stored target word.

The empty case reads the supplied current payload. Each nonempty step
forwards the same stored target payload and tail, without preparation.
-/
@[expose] def finalPoint : (current : Subdivision.Endpoint) →
    ComponentPoint saved payment source coordinates sheet requested current →
    (targets : List Subdivision.Endpoint) →
    PointEntries (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (payment := payment) (requested := requested) targets →
      ComponentPoint saved payment source coordinates sheet requested
        (Subdivision.finalTarget current targets)
  | _current, entry, [], _ => entry
  | _current, _entry, next :: remaining, entries => finalPoint next entries.1 remaining entries.2

/-- The terminal scalar key of a nonempty materialized endpoint word is its original final callback value.

The proof follows the original dependent product spine. It compares only
component fields, without proving whole preparation or callback equality.
-/
theorem finalPoint_ofFn_component : (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (targets : List Subdivision.Endpoint) →
    (make : (endpoint : Subdivision.Endpoint) →
      ComponentPoint saved payment source coordinates sheet requested endpoint) → targets ≠ [] →
    (finalPoint current entry targets
      (ComponentPoint.entriesOfFn targets make)).component =
      (make (Subdivision.finalTarget current targets)).component
  | _current, _entry, [], _make, nonempty => False.elim (nonempty rfl)
  | _current, _entry, [_next], _make, _nonempty => rfl
  | _current, _entry, next :: after :: remaining, make, _nonempty =>
      finalPoint_ofFn_component next (make next) (after :: remaining) make (by intro empty; cases empty)

/-- The original unit-interval dyadic target word is nonempty at every finite depth. -/
private theorem originalTargets_nonempty
    (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    Subdivision.dyadicTargets sampling.stage
      (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint)
      (⟨1, by constructor <;> decide⟩ : Subdivision.Endpoint) ≠ [] := by
  intro empty
  have terminal := Subdivision.dyadicTargets_finalTarget sampling.stage
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint)
    (⟨1, by constructor <;> decide⟩ : Subdivision.Endpoint)
  rewrite [empty] at terminal
  have impossible : (0 : Rational) = 1 := congrArg Subdivision.Endpoint.parameter terminal
  exact (by decide : (0 : Rational) ≠ 1) impossible

/-- The actual per-point normalization request with its fixed source payment and original unit-box start. -/
@[expose] def PointPayment (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :=
  Comparison entry.program.toApproximation
    entry.unitPower.toApproximation sampling.stage
    (movement.outputRequest entry.component).stage (sampling.gap.val / 64)

/-- Pay a stored point's same normalized program once before its two incident edges consume the result. -/
def preparePointPayment (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    PointPayment movement sampling entry :=
  entry.normalization.equivalent.compare sampling.stage
    (movement.outputRequest entry.component).stage (sampling.gap.val / 64)
    sampling.tolerance_positive

/-- One original finite normalization Comparison for each same retained target point occurrence. -/
@[expose] def PointPayments (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (targets : List Subdivision.Endpoint)
    (entries : PointEntries (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (payment := payment) (requested := requested) targets) :=
  List.DependentProduct targets (fun index =>
    PointPayment movement sampling (List.DependentProduct.get targets entries index))

/-- Materialize the actual normalization requests from the already stored target point values.

Each callback reads the original stored point; it never invokes a point,
root, sample or unit producer. The returned product retains one actual
Comparison for every occurrence before the adjacent-edge pass begins.
-/
def preparePointPayments (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (targets : List Subdivision.Endpoint)
    (entries : PointEntries (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (payment := payment) (requested := requested) targets) :
    PointPayments movement sampling targets entries :=
  List.DependentProduct.ofFn targets fun index =>
    preparePointPayment movement sampling (List.DependentProduct.get targets entries index)

/-- Every consecutive edge of the supplied word belongs to the same original paid dyadic edge list.

This proof-only view is used by structural recursion. The public source
construction must derive it from the exact original dyadic-target word;
it is not a caller analytic or spatial-closeness premise.
-/
def WordWithin (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (current : Subdivision.Endpoint) (targets : List Subdivision.Endpoint) : Prop :=
  ∀ edge, edge ∈ Subdivision.parameterEdgesFrom current targets →
    edge ∈ Subdivision.dyadicEdges sampling.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩

/-- The original dyadic-target word supplies its own complete paid-edge membership. -/
private theorem originalWordWithin
    (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    WordWithin sampling ⟨0, by constructor <;> decide⟩
      (Subdivision.dyadicTargets sampling.stage
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) := by
  intro edge member
  exact Eq.mp (congrArg (fun edges : List Subdivision.ParameterEdge => edge ∈ edges)
    (Subdivision.parameterEdgesFrom_dyadicTargets sampling.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)) member

/-- The same retained target-word value supplies its original ordered edge memberships. -/
theorem targetWordWithin
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (targets : TargetWord sampling) :
    WordWithin sampling ⟨0, by constructor <;> decide⟩ targets.val :=
  Eq.mpr (congrArg (fun word : List Subdivision.Endpoint =>
    WordWithin sampling ⟨0, by constructor <;> decide⟩ word) targets.property) (originalWordWithin sampling)

/-- Retain the paid Step for the actual head edge of a nonempty consecutive word. -/
private def headStep {sampling : ComponentSampling saved powers source coordinates sheet initial}
    {current next : Subdivision.Endpoint} {remaining : List Subdivision.Endpoint}
    (word : WordWithin sampling current (next :: remaining)) : sampling.Step :=
  ⟨⟨current, next⟩, word ⟨current, next⟩ (List.Mem.head _)⟩

/-- The same consecutive tail inherits actual membership in the original paid dyadic word. -/
private theorem tailWithin {sampling : ComponentSampling saved powers source coordinates sheet initial}
    {current next : Subdivision.Endpoint} {remaining : List Subdivision.Endpoint}
    (word : WordWithin sampling current (next :: remaining)) : WordWithin sampling next remaining := by
  intro edge member
  exact word edge (List.Mem.tail _ member)

/-- The two original point payments and component equality of one adjacent pair.

Both retained points determine the original programs, independent unit
starts and common tolerance. This exact view uses the existing request
subtype and adds no comparison or point preparation.
-/
@[expose] def PairPayment (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {firstEndpoint lastEndpoint : Subdivision.Endpoint}
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint) : Type :=
  ComponentComparison.Requests first.program first.unitPower last.program last.unitPower
    sampling.stage (movement.outputRequest first.component).stage
    (movement.outputRequest last.component).stage (sampling.gap.val / 64)
    first.component last.component

namespace PairPayment

/-- Retain two supplied normalization comparisons with their actual component equality.

The request stores those same comparison values. The source and target
points provide their existing program and clock indices; neither point
nor comparison is prepared again.
-/
private def ofComparisons (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {firstEndpoint lastEndpoint : Subdivision.Endpoint}
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (firstPayment : PointPayment movement sampling first)
    (lastPayment : PointPayment movement sampling last)
    (same : first.component = last.component) : PairPayment movement sampling first last :=
  ⟨⟨firstPayment, lastPayment⟩, same⟩

end PairPayment

/-- Actual paid adjacent comparisons over one stored point word, in that word's original order.

Only ordinary products and unit are used. Each pair consumes the exact
current and next payload, and the same next payload is the following
pair's left input. No parallel continuation or alternate trace is built.
-/
@[expose] def PairEntries (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (targets : List Subdivision.Endpoint) →
    (entries : PointEntries (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (payment := payment) (requested := requested) targets) → Type
  | _current, _entry, [], _entries => PUnit
  | _current, entry, next :: remaining, entries =>
      PairPayment movement sampling entry entries.1 ×
        PairEntries movement sampling next entries.1 remaining entries.2

section PairProducer

variable {sampling : ComponentSampling saved powers source coordinates sheet initial}
variable (movement sampling)
variable (componentEquality : ∀ (step : sampling.Step)
  (first : ComponentPoint saved payment source coordinates sheet requested step.val.left)
  (last : ComponentPoint saved payment source coordinates sheet requested step.val.right)
  (_firstPayment : PointPayment movement sampling first)
  (_lastPayment : PointPayment movement sampling last), first.component = last.component)

/-- Pay each adjacent edge once using only its two already materialized point payloads.

Both actual point caches and their retained comparisons are passed to the
internally derived branch law as values. Recursive calls forward the same stored right
endpoint; no point producer occurs inside this edge fold.
-/
def preparePairs : (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    PointPayment movement sampling entry →
    (targets : List Subdivision.Endpoint) →
    (entries : PointEntries (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (payment := payment) (requested := requested) targets) →
    PointPayments movement sampling targets entries →
    (word : WordWithin sampling current targets) → PairEntries movement sampling current entry targets entries
  | _current, _entry, _payment, [], _entries, _payments, _word => PUnit.unit
  | _current, entry, payment, next :: remaining, entries, payments, word =>
      let nextEntry := entries.1
      let step := headStep word
      have components := componentEquality step entry nextEntry payment payments.1
      let rest := preparePairs next nextEntry payments.1 remaining entries.2 payments.2 (tailWithin word)
      ⟨PairPayment.ofComparisons movement sampling entry nextEntry payment payments.1 components, rest⟩

end PairProducer

/-- Compose the actual retained adjacent component equalities along their same original ordered point word.

The proof follows stored pair entries and uses scalar equality transitivity.
It changes no native position, comparison index, target or retained output,
and it establishes no transport or global holonomy assertion.
-/
theorem endpoints_component_eq
    {sampling : ComponentSampling saved powers source coordinates sheet initial} :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (targets : List Subdivision.Endpoint) →
    (entries : PointEntries (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (payment := payment) (requested := requested) targets) →
    (word : WordWithin sampling current targets) →
    PairEntries movement sampling current entry targets entries →
      entry.component = (finalPoint current entry targets entries).component
  | _current, _entry, [], _entries, _word, _pairs => rfl
  | _current, _entry, next :: remaining, entries, word, pairs =>
      pairs.1.property.trans (endpoints_component_eq next entries.1 remaining entries.2 (tailWithin word) pairs.2)

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
