module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativePayment
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Preparation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport

/-!
# Retained native-index transport of a boundary point word

The native payments follow the original parameter trace, with the original
endpoint words and the retained native index at the right endpoint.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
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

/-- Retain the native transport payments and endpoint comparisons from one pass through the original trace.

Frame identities, edge displacement and branch component evidence have
already been derived from that trace's original construction and actual
branch payments. Every request below is constructed by prepareNativeStep;
the consumer accepts no native-index or candidate-containment premise.
-/
private def prepareNativeStepsWithChords
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (native : NativePayment anchor degree budget)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (allowance : Rational) (allowanceSmall : allowance ≤ native.allowance)
    (firstStart sourceStart continuedStart lastStart valueStart physicalStart : Nat) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
      current entry fibre trace entries →
    WordComponents anchor current entry trace.targets entries →
    (steps : NativeSteps anchor degree degree_eq budget parameterAt parameterLower current entry fibre trace entries) ×
      NativeSteps.Chords anchor degree degree_eq budget parameterAt parameterLower native.allowance
        firstStart sourceStart continuedStart lastStart current entry fibre trace entries steps
  | _current, _entry, _fibre, .nil _ _, _entries, _paid, _components => ⟨PUnit.unit, Unit.unit⟩
  | current, entry, fibre, .cons next nextFibre _ordered _small move remaining, entries, paid, components =>
      let nextEntry := entries.1
      have nextOriginal := tracePayment_original anchor degree degree_eq budget
        parameterAt parameter_eq parameterLower allowance next nextEntry nextFibre remaining entries.2 paid.2.2
      have nextComponent := wordComponents_first anchor next nextEntry remaining.targets entries.2 components.2
      let this := prepareNativeStepWithChord saved coordinates sheet requested anchor degree degree_eq
        (firstEndpoint := current) (lastEndpoint := next) entry nextEntry budget native
        parameterAt parameter_eq parameterLower fibre nextFibre paid.1 nextOriginal move components.1
        nextComponent (paid.2.1.trans allowanceSmall)
        firstStart sourceStart continuedStart lastStart valueStart physicalStart
      let rest := prepareNativeStepsWithChords anchor degree degree_eq budget native parameterAt parameter_eq
        parameterLower allowance
        allowanceSmall firstStart sourceStart continuedStart lastStart valueStart physicalStart
        next nextEntry nextFibre remaining entries.2 paid.2.2 components.2
      ⟨(this.1, rest.1), (this.2, rest.2)⟩

/-- The actual trace's native payments identify its supplied original right endpoint.

The same source fibre and trace are retained beside their original Transport.
The final scalar field compares that Transport's complete endpoint map
with the original right Point; it does not identify independent endpoint samplers.
-/
@[expose] public def NativeTransport
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    (rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (targets : List Subdivision.Endpoint)
    (points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (allowance : Rational)
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) :=
  let parameterLower := actual.1
  let sourceFibre := actual.2.2.2.2.1
  let trace := actual.2.2.2.2.2.1
  let transport := actual.2.2.2.2.2.2
  NativeSteps anchor degree degree_eq budget parameterAt parameterLower
    ⟨0, by constructor <;> decide⟩ anchor sourceFibre.val trace.val
    (castWord trace.property.1.symm points) ×
  {index : Fin degree.value //
    index = transport.val.matching.forward
      (anchor.nativeIndex degree ((anchor.roots.degree_eq anchor.roots).trans degree_eq)) ∧
    index = rightPoint.nativeIndex degree ((rightPoint.roots.degree_eq anchor.roots).trans degree_eq)}

/-- The exact comparison spine indexed by a supplied original native transport.

The transport, point word and original native steps are supplied values.
Every endpoint comparison belongs to those fields and their original clocks.
-/
@[expose] public def NativeTransport.ChordSpine
    (anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (rightPoint : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.last)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (targets : List Subdivision.Endpoint)
    (points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (allowance : Rational)
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt parameter_eq
      targets points allowance)
    (value : NativeTransport anchor degree degree_eq rightPoint budget parameterAt parameter_eq
      targets points allowance actual)
    (tolerance : Rational) (firstStart sourceStart continuedStart lastStart : Nat) : Type _ :=
  let parameterLower := actual.1
  let fibre := actual.2.2.2.2.1
  let trace := actual.2.2.2.2.2.1
  NativeSteps.Chords anchor degree degree_eq budget parameterAt parameterLower tolerance
    firstStart sourceStart continuedStart lastStart Subdivision.Endpoint.first anchor fibre.val trace.val
    (castWord trace.property.1.symm points) value.1

/-- The original native transport together with its same ordered endpoint comparisons.

The extra family indexes the original steps and complete held trace. Each
comparison retains its two original chart names and physical stage proof.
-/
@[expose] public def NativeTransport.WithChords
    (anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (rightPoint : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.last)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (targets : List Subdivision.Endpoint)
    (points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (allowance : Rational)
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt parameter_eq
      targets points allowance)
    (tolerance : Rational) (firstStart sourceStart continuedStart lastStart : Nat) : Type _ :=
  (value : NativeTransport anchor degree degree_eq rightPoint budget parameterAt parameter_eq
    targets points allowance actual) ×
    NativeTransport.ChordSpine anchor degree degree_eq rightPoint budget parameterAt parameter_eq
      targets points allowance actual value tolerance firstStart sourceStart continuedStart lastStart

namespace NativeTransport

/-- The same retained native transport sends its original source index to the original right index.

Both scalar equalities come from the saved output index of this actual
native value. The original packed transport, endpoint Points and degree
proofs remain its supplied parents; no step bank or point is reconstructed.
-/
public theorem forward
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {degree_eq : anchor.roots.degree.val = degree}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance)
    (value : NativeTransport anchor degree degree_eq rightPoint budget parameterAt parameter_eq
      targets points allowance actual) :
    (ParameterTransport.matching actual).forward
      (anchor.nativeIndex degree ((anchor.roots.degree_eq anchor.roots).trans degree_eq)) =
      rightPoint.nativeIndex degree ((rightPoint.roots.degree_eq anchor.roots).trans degree_eq) :=
  value.2.property.1.symm.trans value.2.property.2

end NativeTransport

/-- Retain the original transport and both named comparisons after its branch component payments.

The actual source/trace values come from prepareTransport. Their original
point-frame and allowance readbacks were proved during its sole trace fold.
The callback and final-word identities are used only in scalar proofs of the
original right endpoint; no point producer is run by this operation.
-/
public def prepareNativeTransportWithChords
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    (rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (native : NativePayment anchor degree budget)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (targets : List Subdivision.Endpoint)
    (points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (allowance : Rational) (allowanceSmall : allowance ≤ native.allowance)
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance)
    (components : WordComponents anchor ⟨0, by constructor <;> decide⟩ anchor targets points)
    (make : ∀ endpoint, ComponentPoint saved payment source coordinates sheet requested endpoint)
    (points_eq : points = entriesOfFn targets make)
    (make_one : make ⟨1, by constructor <;> decide⟩ = rightPoint)
    (nonempty : targets ≠ [])
    (finalEndpoint : Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ targets =
      ⟨1, by constructor <;> decide⟩)
    (firstStart sourceStart continuedStart lastStart valueStart physicalStart : Nat) :
    NativeTransport.WithChords anchor degree degree_eq rightPoint budget parameterAt parameter_eq
      targets points allowance actual native.allowance firstStart sourceStart continuedStart lastStart := by
  rcases actual with ⟨parameterLower, first, _fibres, last, sourceFibre, trace, transport⟩
  let entries := castWord trace.property.1.symm points
  have paid := trace.property.2 trace.property.1
  have componentRead := castWord_components anchor ⟨0, by constructor <;> decide⟩ anchor
    trace.property.1.symm points components
  let steps := prepareNativeStepsWithChords anchor degree degree_eq budget native parameterAt parameter_eq
    parameterLower allowance
    allowanceSmall firstStart sourceStart continuedStart lastStart valueStart physicalStart
    ⟨0, by constructor <;> decide⟩ anchor sourceFibre.val trace.val entries paid componentRead
  have forwarded := nativeSteps_forward anchor degree degree_eq budget parameterAt parameterLower
    ⟨0, by constructor <;> decide⟩ anchor sourceFibre.val trace.val entries steps.1
  have originalPoints := congrArg (fun values : WordEntries (saved := saved) (payment := payment)
      (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested) targets =>
      finalNativeIndex anchor degree degree_eq ⟨0, by constructor <;> decide⟩ anchor targets values) points_eq
  have finalRead := finalNativeIndex_ofFn anchor degree degree_eq
    ⟨0, by constructor <;> decide⟩ anchor targets make nonempty
  have endpointRead := congrArg (fun endpoint : Subdivision.Endpoint =>
      (make endpoint).nativeIndex degree (((make endpoint).roots.degree_eq anchor.roots).trans degree_eq))
    finalEndpoint
  have rightRead := congrArg (fun entry : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩ =>
      entry.nativeIndex degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)) make_one
  have terminalRead := (finalNativeIndex_cast anchor degree degree_eq ⟨0, by constructor <;> decide⟩ anchor
    trace.property.1.symm points).trans (originalPoints.trans (finalRead.trans (endpointRead.trans rightRead)))
  have traceRead := (transport.property.2
    (anchor.nativeIndex degree ((anchor.roots.degree_eq anchor.roots).trans degree_eq))).trans
      (forwarded.trans terminalRead)
  have matchingRead := (transport.val.matching_trace
    (anchor.nativeIndex degree ((anchor.roots.degree_eq anchor.roots).trans degree_eq))).trans traceRead
  exact ⟨⟨steps.1, ⟨rightPoint.nativeIndex degree ((rightPoint.roots.degree_eq anchor.roots).trans degree_eq),
    matchingRead.symm, rfl⟩⟩, steps.2⟩

/-- Prepare the original native transport and read its native-index payments and final label. -/
public def prepareNativeTransport :=
  fun {sheets curve prepared charts coefficients rows start retained neighborhoods higher movementStart}
    {saved extra payment source coordinates sheet requested} anchor degree degree_eq rightPoint budget native
    parameterAt parameter_eq targets points allowance allowanceSmall actual components make points_eq make_one
    nonempty finalEndpoint firstStart sourceStart continuedStart lastStart valueStart physicalStart =>
  (@prepareNativeTransportWithChords sheets curve prepared charts coefficients rows start retained neighborhoods higher
    movementStart saved extra payment source coordinates sheet requested anchor degree degree_eq rightPoint budget
    native
    parameterAt parameter_eq targets points allowance allowanceSmall actual components make points_eq make_one
    nonempty finalEndpoint firstStart sourceStart continuedStart lastStart valueStart physicalStart).1

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
