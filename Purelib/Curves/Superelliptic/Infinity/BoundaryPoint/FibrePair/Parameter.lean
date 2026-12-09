module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation

/-!
# The same paired q fibre in another reciprocal program

Two programs given by the same signed occurrence evaluate to the same
scalar at the shared clock. This transports the existing prepared fibre
without changing its Point, budget or original frame.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint.QEntry

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power (Frame)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹ (saved.framed.bank.radius ^ 2)⁻¹ degree}
  {parameterAt : Rational → Canonical}
  {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
  {endpoint : Subdivision.Endpoint}

/-- Transporting the scalar parameter of a Point's original frame preserves its exact readback. -/
private theorem frameAt_transport
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degreeRead : entry.roots.degree.val = degree)
    {first last : Canonical} (same : first = last)
    (firstRead : first = ((saved.occurrences.get source).point endpoint.parameter)⁻¹)
    (lastRead : last = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    Eq.mp (congrArg (fun value : Canonical => Frame.Realization value degree) same)
      (entry.frameAt degree degreeRead first firstRead) =
        entry.frameAt degree degreeRead last lastRead := by
  cases same
  rfl

/-- Retag the same prepared q fibre into another reciprocal program for the same signed source.

The two program equations identify a single scalar parameter at the
retained clock. Only this scalar and its lower-bound proof change the
fibre indices. The result retains the original Point and full numerical
fibre, together with their original-frame readback at the new index.
-/
def onProgram
    (entry : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint)
    (next : Rational → Canonical)
    (next_eq : ∀ time, next time = ((saved.occurrences.get source).point time)⁻¹) :
    QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget next next_eq endpoint := by
  let first := parameterAt endpoint.parameter
  let last := next endpoint.parameter
  let firstRead := parameter_eq endpoint.parameter
  let lastRead := next_eq endpoint.parameter
  let same : first = last := firstRead.trans lastRead.symm
  let paid := ComponentPoint.parameter_lower next next_eq endpoint.parameter endpoint.inside
  let fibre := ParameterBudget.FibreAt.atValue entry.2.val last same paid
  let transport : Frame.Realization first degree → Frame.Realization last degree :=
    Eq.mp (congrArg (fun value : Canonical => Frame.Realization value degree) same)
  have original := ParameterBudget.FibreAt.atValue_original entry.2.val last same paid
  have retained := (congrArg transport entry.original).trans
    (frameAt_transport entry.1 entry.degree_eq same firstRead lastRead)
  exact ⟨entry.1, fibre, ⟨entry.degree_eq, original.trans retained⟩⟩

/-- Changing the reciprocal program retains the identical signed Point. -/
theorem onProgram_point
    (entry : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint)
    (next : Rational → Canonical)
    (next_eq : ∀ time, next time = ((saved.occurrences.get source).point time)⁻¹) :
    (entry.onProgram next next_eq).1 = entry.1 := (rfl)

/-- Transport the same complete Point and q-fibre pair along its actual endpoint parameter equality.

Both cached numerical values travel together. Only the original Endpoint
record is identified; its inside proof and the same fibre's lower proof
remain erased index evidence, without preparing another Point or bank.
-/
def atParameter
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {endpoint other : Subdivision.Endpoint}
    (entry : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) (same : endpoint.parameter = other.parameter) :
    QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq other := by
  let anchor : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  have endpoints : endpoint = other := congrArg Subdivision.ParameterEdge.right
    (Subdivision.ParameterEdge.eq_of_parameters ⟨anchor, endpoint⟩ ⟨anchor, other⟩ ⟨rfl, same⟩)
  exact endpoints ▸ entry

/-- Retagging a pair at its own endpoint returns the identical Point and whole prepared-fibre caches. -/
theorem atParameter_self
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {endpoint : Subdivision.Endpoint}
    (entry : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) : atParameter entry rfl = entry := by
  cases endpoint
  rfl

/-- Retagging the complete pair reads the same original Point as its own clock transport. -/
theorem atParameter_point
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {endpoint other : Subdivision.Endpoint}
    (entry : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) (same : endpoint.parameter = other.parameter) :
    (entry.atParameter same).1 = entry.1.atParameter same := by
  cases endpoint with
  | mk first firstInside =>
    cases other with
    | mk last lastInside =>
      change first = last at same
      cases same
      unfold atParameter ComponentPoint.atParameter
      rfl

end BoundaryGrid.ComponentPoint.QEntry
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
