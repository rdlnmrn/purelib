module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.PointFibre
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Original bank frames of retained q transports

The retagged source and cyclic target agree with the same original bank
frames. The terminal readbacks compose this agreement with the stored trace.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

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

/-- The exact original-frame agreement with the same supplied global q-bank endpoints.

Both retags act on the stored packed source and terminal. The bank rows,
point equations and complete original realizations remain their original
values; this proposition prepares or reconstructs no owner.
-/
@[expose] public def BankOriginals (bank : Fibres.ParameterBank saved requested)
    (degreeRead : anchor.roots.degree.val = bank.degree.val)
    (actual : ParameterTransport anchor rightPoint bank.degree.val degreeRead bank.budget parameterAt
      parameter_eq targets points allowance) : Prop :=
  let index := Fin.cast saved.sources.positions_length source
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
  let canonicalLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
  (ParameterBudget.FibreAt.atValue (sourceFibre actual) (canonical 0)
    (parameter_eq 0) (canonicalLower 0 (by constructor <;> decide))).original =
      (ParameterBudget.FibreAt.atValue (bank.get index).1 (canonical 0)
        (congrArg (fun point : Canonical => point⁻¹)
          (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained bank source))
        (canonicalLower 0 (by constructor <;> decide))).original ∧
  (ParameterBudget.FibreAt.atValue (terminalFibre actual) (canonical 1)
    (parameter_eq 1) (canonicalLower 1 (by constructor <;> decide))).original =
      (ParameterBudget.FibreAt.atValue (bank.get next).1 (canonical 1)
        (congrArg (fun point : Canonical => point⁻¹)
          (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained bank source))
        (canonicalLower 1 (by constructor <;> decide))).original

end ParameterTransport

end ComponentPoint

namespace ComponentPoint.ParameterTransport

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

/-- Scalar retagging of the packed trace retains its same original terminal realization.

The complete transport is supplied as a value. Its actual source and
trace are retagged together; the retained terminal fibre and original
point data identify the same final realization. No Point, fibre, trace,
frame or program is prepared by this scalar readback.
-/
private theorem terminal_atValues_original
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {anchor : ComponentPoint saved payment source coordinates sheet requested zero}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested one}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : ComponentPoint.WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt
      parameter_eq targets points allowance)
    (canonicalLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → saved.framed.bank.ambient.normSqBound⁻¹ ≤
      normSq (((saved.occurrences.get source).point time)⁻¹)) :
    let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
    let coarse := ParameterBudget.Trace.atValues canonicalLower parameter_eq zero
      (sourceFibre actual) (packedData actual).trace
    let coarseEnd : coarse.endpoint = one :=
      (ParameterBudget.Trace.atValues_endpoint canonicalLower parameter_eq (packedData actual).trace).trans
        (packedData actual).endpoint
    (coarse.fibreAt one coarseEnd).original =
      (ParameterBudget.FibreAt.atValue (terminalFibre actual) (canonical 1) (parameter_eq 1)
        (canonicalLower 1 (by constructor <;> decide))).original := by
  let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
  let coarse := ParameterBudget.Trace.atValues canonicalLower parameter_eq zero
    (sourceFibre actual) (packedData actual).trace
  have coarseEnd : coarse.endpoint = one :=
    (ParameterBudget.Trace.atValues_endpoint canonicalLower parameter_eq (packedData actual).trace).trans
      (packedData actual).endpoint
  let terminal := coarse.fibreAt one coarseEnd
  let originalTarget := HomotopyPayment.PointFibre.ofFibre budget (parameterAt 1)
    (lower_bound actual 1 (by constructor <;> decide)) (terminalFibre actual)
  have targetData :
      (⟨canonical 1, canonicalLower 1 (by constructor <;> decide), terminal⟩ :
        (point : Canonical) × PSigma fun paid : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq point =>
          ParameterBudget.FibreAt budget point paid) = originalTarget.data :=
    (ParameterBudget.Trace.fibreAt_data budget canonical canonicalLower coarse one coarseEnd).trans
      ((ParameterBudget.Trace.atValues_terminal_data canonicalLower parameter_eq (packedData actual).trace).trans
        (ParameterBudget.Trace.fibreAt_data budget parameterAt (lower_bound actual)
          (packedData actual).trace one (packedData actual).endpoint).symm)
  have fromData := HomotopyPayment.PointFibre.original_of_point_data terminal originalTarget targetData
    (canonical 1) rfl (parameter_eq 1) (canonicalLower 1 (by constructor <;> decide))
  have targetView := HomotopyPayment.PointFibre.atValue_original originalTarget (canonical 1)
    (parameter_eq 1) (canonicalLower 1 (by constructor <;> decide))
  have targetRaw := ParameterBudget.FibreAt.atValue_original (terminalFibre actual) (canonical 1)
    (parameter_eq 1) (canonicalLower 1 (by constructor <;> decide))
  exact (ParameterBudget.FibreAt.atValue_original terminal (canonical 1) rfl
    (canonicalLower 1 (by constructor <;> decide))).symm.trans
      (fromData.trans (targetView.trans targetRaw.symm))

/-- The retagged packed trace ends in the same original cyclic-target bank frame.

The complete retained transport and its bank agreement are supplied as
values. Scalar endpoint transport composes with that same agreement;
the bank, trace, terminal fibre and original realizations are unchanged.
-/
public theorem bank_terminal_atValues_original
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {anchor : ComponentPoint saved payment source coordinates sheet requested zero}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested one}
    (bank : Fibres.ParameterBank saved requested)
    (degree_eq : anchor.roots.degree.val = bank.degree.val)
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : ComponentPoint.WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint bank.degree.val degree_eq bank.budget parameterAt
      parameter_eq targets points allowance)
    (originals : BankOriginals bank degree_eq actual) :
    let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
    let canonicalLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
    let coarse := ParameterBudget.Trace.atValues canonicalLower parameter_eq zero
      (sourceFibre actual) (packedData actual).trace
    let coarseEnd : coarse.endpoint = one :=
      (ParameterBudget.Trace.atValues_endpoint canonicalLower parameter_eq (packedData actual).trace).trans
        (packedData actual).endpoint
    let index := Fin.cast saved.sources.positions_length source
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
    (coarse.fibreAt one coarseEnd).original =
      (ParameterBudget.FibreAt.atValue (bank.get next).1 (canonical 1)
        (congrArg (fun point : Canonical => point⁻¹)
          (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained bank source))
        (canonicalLower 1 (by constructor <;> decide))).original :=
  (terminal_atValues_original actual
    (ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
      (fun _ => rfl))).trans originals.2

end ComponentPoint.ParameterTransport

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
