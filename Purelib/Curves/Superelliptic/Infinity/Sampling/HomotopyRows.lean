module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.Interpolation
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport

/-!
# Homotopy rows of the retained boundary parameter transport

The original q source fibre and fine trace supply the homotopy source row.
The saved fold records its action on the original chord and retains the
same first homotopy point and fibre.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

open SourceOccurrences.ReciprocalChordSampling

/-- The original q transport's retained H trace and actual source/chord row fold.

The exact view selects only the q source and trace already stored beside
their original Transport. It does not reconstruct a Point, root frame,
prepared fibre, target word or budget.
-/
@[expose] public def HomotopyRows
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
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
    {points : ComponentPoint.WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (sampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : HomotopyPayment sampling degree)
    (actual : ComponentPoint.ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Type 3 :=
  let parameterLower := actual.1
  let sourceFibre := actual.2.2.2.2.1
  let trace := actual.2.2.2.2.2.1
  let transported := actual.2.2.2.2.2.2
  {rows : HomotopyPayment.SourceTraceRows homotopy rfl rfl
      budget parameterAt parameter_eq parameterLower sourceFibre.val trace.val //
    ∀ index, (HomotopyPayment.SourceRows.chordMatching
      ⟨0, by constructor <;> decide⟩
      (Subdivision.dyadicTargets homotopy.clocks.stage
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
        (HomotopyPayment.SourceFold.rows rows.2.2.val)).forward index =
          transported.val.matching.forward index}

namespace HomotopyRows

variable {extra : Option (List Rational)} {payment : OuterRadius retained extra}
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
  {points : ComponentPoint.WordEntries (saved := saved) (payment := payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
  {allowance : Rational}
  {sampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
    (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial}

/-- The same scalar lower bound of the retained boundary grid. -/
private theorem lower_identity : saved.framed.bank.radius ^ 2 = saved.framed.bank.radius ^ 2 := rfl

/-- The same scalar upper bound of the retained boundary grid. -/
private theorem upper_identity :
    saved.framed.bank.ambient.normSqBound = saved.framed.bank.ambient.normSqBound := rfl

/-- The exact original H source-trace and row-fold field over the retained q transport value. -/
private def Prepared (homotopy : HomotopyPayment sampling degree)
    (actual : ComponentPoint.ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) : Type 3 :=
  HomotopyPayment.SourceTraceRows homotopy
    (lower_identity (saved := saved)) (upper_identity (saved := saved)) budget parameterAt parameter_eq
    (ComponentPoint.ParameterTransport.lower_bound actual)
    (ComponentPoint.ParameterTransport.firstFibre actual) (ComponentPoint.ParameterTransport.fineTrace actual)

/-- The same complete source/chord matching readback attached to the original row-fold field. -/
private def Agreement (homotopy : HomotopyPayment sampling degree)
    (actual : ComponentPoint.ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) (value : Prepared homotopy actual) : Prop :=
  ∀ index, (HomotopyPayment.SourceRows.chordMatching
    ⟨0, by constructor <;> decide⟩
    (Subdivision.dyadicTargets homotopy.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
      (HomotopyPayment.SourceFold.rows value.2.2.val)).forward index =
        (ComponentPoint.ParameterTransport.matching actual).forward index

/-- Read the original H source-trace and complete row-fold value through its exact named field types. -/
private def preparedRows (homotopy : HomotopyPayment sampling degree)
    (actual : ComponentPoint.ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) (cache : HomotopyRows sampling homotopy actual) :
    Prepared homotopy actual :=
  Subtype.val (α := Prepared homotopy actual) (p := Agreement homotopy actual) cache

/-- Read the same original first point/fibre cache from the supplied row-fold value. -/
public def sourcePoint (homotopy : HomotopyPayment sampling degree)
    (actual : ComponentPoint.ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance) (cache : HomotopyRows sampling homotopy actual) :
    HomotopyPayment.PointFibre homotopy.budget (((saved.occurrences.get source).point 0)⁻¹) :=
  HomotopyPayment.SourceTraceRows.sourcePoint homotopy
    (lower_identity (saved := saved)) (upper_identity (saved := saved)) (preparedRows homotopy actual cache)

end HomotopyRows

/-- Build the actual retained H row fold from the same q transport and paid source depth. -/
public def prepareHomotopyRows
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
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
    {points : ComponentPoint.WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (sampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : HomotopyPayment sampling degree)
    (actual : ComponentPoint.ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance)
    (depth : Nat) (paid : homotopy.clocks.stage + homotopy.clocks.stage ≤ depth)
    (word : targets = Subdivision.dyadicTargets depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    HomotopyRows sampling homotopy actual := by
  rcases actual with ⟨parameterLower, _first, _fibres, _last, sourceFibre, trace, transported⟩
  let rows := HomotopyPayment.prepareSourceTraceRows
    homotopy rfl rfl budget parameterAt parameter_eq parameterLower sourceFibre.val trace.val depth paid
    (trace.property.1.trans word)
  have matching (index : Fin degree.value) :=
    (rows.2.2.property index).trans
      ((transported.val.matching_trace index).trans (transported.property.2 index)).symm
  exact ⟨rows, matching⟩

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
