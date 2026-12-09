module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

/-!
# Retained q parameter transport

The original source fibre, fine trace and packed endpoint transport retain
their actual endpoint frames and target word. The readbacks use those
stored values with their original indices.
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
open Purelib.RootIsolation.Power (Frame)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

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

/-- The shared original q fibres, trace and supplied endpoint frames.

The source fibre and trace are retained as their original values beside
Transport.ofTrace, which consumes those same values once. Their proof
fields identify the point frames and paid word without another continuation.
-/
@[expose] public def ParameterTransport
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (targets : List Subdivision.Endpoint)
    (points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (allowance : Rational) :=
  PSigma fun parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time) =>
    (first : {value : Frame.Realization (parameterAt 0) degree // value =
      anchor.frameAt degree degree_eq (parameterAt 0) (parameter_eq 0)}) ×
      (_fibres : ParameterBudget.Trace.TargetFibres budget parameterAt parameterLower targets) ×
      (last : {value : Frame.Realization (parameterAt 1) degree // value =
        rightPoint.frameAt degree ((rightPoint.roots.degree_eq anchor.roots).trans degree_eq)
          (parameterAt 1) (parameter_eq 1)}) ×
      (sourceFibre : {value : ParameterBudget.Fibre budget parameterAt parameterLower
        ⟨0, by constructor <;> decide⟩ // value.original = first.val}) ×
      (trace : {value : ParameterBudget.Trace budget parameterAt parameterLower
          ⟨0, by constructor <;> decide⟩ sourceFibre.val //
        value.targets = targets ∧ ∀ word : value.targets = targets,
          TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
            ⟨0, by constructor <;> decide⟩ anchor sourceFibre.val value (castWord word.symm points)}) ×
      {transport : ParameterBudget.Transport budget parameterAt parameterLower
          ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ first.val last.val //
        transport.trace.targets = targets ∧ ∀ index,
          transport.trace.matching.forward index = trace.val.matching.forward index}

namespace ParameterTransport

variable {anchor : ComponentPoint saved payment source coordinates sheet requested
    ⟨0, by constructor <;> decide⟩}
  {rightPoint : ComponentPoint saved payment source coordinates sheet requested
    ⟨1, by constructor <;> decide⟩}
  {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  {parameterAt : Rational → Canonical}
  {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
  {targets : List Subdivision.Endpoint}
  {points : WordEntries (saved := saved) (payment := payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
  {allowance : Rational}

/-- The same source endpoint of the retained parameter transport. -/
@[expose] public def zero : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩

/-- The same terminal endpoint of the retained parameter transport. -/
@[expose] public def one : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩

/-- Read the actual scalar payment retained by this same transport. -/
public theorem lower_bound
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {requested : Nat}
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) :
    ∀ time, 0 ≤ time ∧ time ≤ 1 → saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time) := actual.1

/-- The exact source-fibre field type over the retained transport value. -/
@[expose] public def SourceFibre
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Type 1 :=
  ParameterBudget.Fibre budget parameterAt (lower_bound actual) zero

/-- The original first-fibre field retains its same first realization. -/
@[expose] public def FirstAgreement
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) (value : SourceFibre actual) : Prop := value.original = actual.2.1.val

/-- Read the original source fibre stored beside the fine trace, without identifying it with the packed source. -/
@[expose] public def firstFibre
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : SourceFibre actual :=
  Subtype.val (α := SourceFibre actual) (p := FirstAgreement actual) actual.2.2.2.2.1

/-- The exact fine-trace type over its own stored original source fibre. -/
@[expose] public def FineTrace
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Type 1 :=
  ParameterBudget.Trace budget parameterAt (lower_bound actual) zero (firstFibre actual)

/-- The original fine-trace field retains its same word and Point-payment proof. -/
@[expose] public def FineAgreement
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) (value : FineTrace actual) : Prop :=
  value.targets = targets ∧ ∀ word : value.targets = targets,
    TracePayment anchor degree degree_eq budget parameterAt parameter_eq (lower_bound actual) allowance
      zero anchor (firstFibre actual) value (castWord word.symm points)

/-- Read the same complete fine trace stored beside the packed endpoint transport. -/
@[expose] public def fineTrace
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : FineTrace actual :=
  Subtype.val (α := FineTrace actual) (p := FineAgreement actual) actual.2.2.2.2.2.1

/-- The exact packed endpoint-transport field type with its original retained endpoint realizations. -/
@[expose] public def PackedData
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Type 1 :=
  ParameterBudget.Transport budget parameterAt (lower_bound actual) zero one actual.2.1.val actual.2.2.2.1.val

/-- The original word and action readbacks attached to the same packed transport field. -/
@[expose] public def PackedAgreement
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) (value : PackedData actual) : Prop :=
  value.trace.targets = targets ∧ ∀ index,
    value.trace.matching.forward index = (fineTrace actual).matching.forward index

/-- The exact original packed field, with its original predicate named separately. -/
@[expose] public def Packed
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Type 1 :=
  {value : PackedData actual // PackedAgreement actual value}

/-- Read the same complete packed transport and its two retained scalar readbacks. -/
@[expose] public def packed
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Packed actual := actual.2.2.2.2.2.2

/-- Read the same packed endpoint transport through its exact original data-field view. -/
@[expose] public def packedData
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : PackedData actual :=
  Subtype.val (α := PackedData actual) (p := PackedAgreement actual) (packed actual)

/-- Read the packed transport's actual source fibre without expanding its readback subtype in a caller. -/
@[expose] public def sourceFibre
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : SourceFibre actual := (packedData actual).source

/-- The exact original terminal-fibre type of the packed endpoint transport. -/
@[expose] public def TerminalFibre
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Type 1 :=
  ParameterBudget.Fibre budget parameterAt (lower_bound actual) one

/-- Read the packed transport's actual terminal fibre through the same original generic accessor. -/
@[expose] public def terminalFibre
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : TerminalFibre actual := (packedData actual).terminal

/-- Read the actual complete endpoint action of this same stored transport value. -/
@[expose] public def matching
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Fin.Bijection degree.value degree.value := (packedData actual).matching

/-- The packed source retains its own original first realization. -/
private theorem source_original
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {requested : Nat}
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : (sourceFibre actual).original = actual.2.1.val :=
  (packedData actual).source_original

/-- The packed terminal retains its own original last realization. -/
private theorem terminal_original
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {requested : Nat}
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : (terminalFibre actual).original = actual.2.2.2.1.val :=
  (packedData actual).terminal_original

/-- Read the packed trace's original target word through the same retained transport value. -/
public theorem packed_targets
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {requested : Nat}
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : (packedData actual).trace.targets = targets :=
  (packed actual).property.1

/-- Read the same packed trace's selected index through its retained complete endpoint action. -/
public theorem packed_matching
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {requested : Nat}
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) (index : Fin degree.value) :
    (packedData actual).trace.matching.forward index = (matching actual).forward index :=
  ((packedData actual).matching_trace index).symm

end ParameterTransport

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
