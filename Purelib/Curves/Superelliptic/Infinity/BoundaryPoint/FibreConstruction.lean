module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair.Parameter
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ReciprocalFrame
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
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
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Linear

/-!
# Retained point and fibre construction

The higher and reciprocal constructors consume the supplied root and
matching caches. Each original point and common-budget fibre is prepared
once, and the terminal target reads its same retained pair.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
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

section JointPointProducer

variable (curve prepared charts rows retained)

/-- Prepare one higher Point and one common-budget q fibre from its same retained infinity values.

The original higher Point constructor materializes its named realization
once. The q preparation uses that exact realization after its scalar
degree and parameter transports. Neither roots, inputs nor the ordinary
matching is prepared by this operation.
-/
def prepareHigherQEntry
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat)
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (endpoint : Subdivision.Endpoint)
    (outside : payment.radius.val ^ 2 ≤ normSq ((saved.occurrences.get source).point endpoint.parameter))
    (roots : payment.ParameterRoots ((saved.occurrences.get source).point endpoint.parameter) outside requested)
    (inputs : roots.Inputs) (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (realization : OuterRadius.ParameterRoots.Realization roots) :
    QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint := by
  let entry := prepareComponentPoint curve prepared charts rows retained saved payment source coordinates sheet
    requested endpoint ((saved.occurrences.get source).point endpoint.parameter) outside rfl roots inputs matched
    realization
  have same : entry.roots.degree.val = degree := (entry.roots.degree_eq anchor.roots).trans degree_eq
  let actual := entry.frameAt degree same (parameterAt endpoint.parameter) (parameter_eq endpoint.parameter)
  let fibre := ParameterBudget.FibreAt.ofPositiveOriginal budget (parameterAt endpoint.parameter)
    (parameter_lower parameterAt parameter_eq endpoint.parameter endpoint.inside)
    (parameter_upper budget parameterAt parameter_eq endpoint.parameter endpoint.inside) actual
  exact ⟨entry, fibre, same, ParameterBudget.FibreAt.ofPositiveOriginal_original budget
    (parameterAt endpoint.parameter) (parameter_lower parameterAt parameter_eq endpoint.parameter endpoint.inside)
    (parameter_upper budget parameterAt parameter_eq endpoint.parameter endpoint.inside) actual⟩

/-- Prepare a reciprocal Point with the identical q fibre already built under its actual transport budget.

The positive q-fibre factory runs once before the original Point factory.
That same fibre, its original realization and prepared rows are retained
in the Point and returned beside it. The supplied reciprocal inputs and
ordinary matching remain the original values; no second q preparation is
performed by the Point constructor or the later spine consumer.
-/
def prepareLinearQEntry
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (endpoint : Subdivision.Endpoint)
    (outside : payment.radius.val ^ 2 ≤ normSq ((saved.occurrences.get source).point endpoint.parameter))
    (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs ((saved.occurrences.get source).point endpoint.parameter) outside one)
    (matched : ReciprocalInputs.FibreMatchingAt inputs) :
    QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree.val budget (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      endpoint := by
  let point : Point saved payment source endpoint :=
    ⟨(saved.occurrences.get source).point endpoint.parameter, rfl, outside⟩
  let parameterAt := fun time => ((saved.occurrences.get source).point time)⁻¹
  have parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹ := fun _ => rfl
  let fibre := ParameterBudget.FibreAt.ofParameter budget point.val⁻¹
    (parameter_lower parameterAt parameter_eq endpoint.parameter endpoint.inside)
    (parameter_upper budget parameterAt parameter_eq endpoint.parameter endpoint.inside)
  let entries := OuterRadius.ReciprocalInputs.prepareFrameEntries degree.val degree.property budget inputs fibre
  let entry := prepareReciprocalComponentPoint curve prepared charts rows retained saved payment source coordinates
    sheet requested endpoint point one inputs matched degree budget fibre entries
  have frameRead := prepareReciprocalComponentPoint_frameAt curve prepared charts rows retained saved payment
    source coordinates sheet requested endpoint point one inputs matched degree budget fibre entries
    (parameterAt endpoint.parameter) (parameter_eq endpoint.parameter)
  refine ⟨entry, fibre, ?_⟩
  rcases frameRead with ⟨same, owned⟩
  exact ⟨same, owned.symm⟩

end JointPointProducer

/-- Reuse the supplied terminal Point and q bank at parameter one, applying the actual pair producer elsewhere.

The positional endpoint test is the original terminal test. The terminal
branch transports that entire retained pair, and the other branch fully
applies the supplied interior producer once. Repeated terminal occurrences
therefore read the same prepared caches without a scalar-key search.
-/
def qTarget
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    (last : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq ⟨1, by constructor <;> decide⟩)
    (make : ∀ endpoint, QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint)
    (endpoint : Subdivision.Endpoint) :
    QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint :=
  if terminal : endpoint.parameter = 1 then QEntry.atParameter last terminal.symm else make endpoint

/-- The actual paired terminal selector returns the identical supplied Point and whole q-fibre value. -/
theorem qTarget_one
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    (last : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq ⟨1, by constructor <;> decide⟩)
    (make : ∀ endpoint, QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) :
    qTarget last make ⟨1, by constructor <;> decide⟩ = last := by
  unfold qTarget
  rewrite [dite_eq_left rfl]
  exact QEntry.atParameter_self last

end ComponentPoint

namespace ComponentPoint.Realization

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length} {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Retain one supplied reciprocal q fibre and its original named readings as its exact realization.

The actual point, reciprocal inputs, degree, budget, paid bound, complete
fibre and FrameEntries are supplied values. This constructor stores the
same six fields without preparing any root, input, frame or sample cache.
-/
@[expose] def ofReciprocal
    (point : Point saved payment source endpoint) (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point.val point.property.2 one)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    {lowerBound ceiling : Fraction.Rational} (budget : ParameterBudget lowerBound ceiling degree.val)
    (paid : lowerBound ≤ normSq point.val⁻¹)
    (fibre : ParameterBudget.FibreAt budget point.val⁻¹ paid)
    (entries : OuterRadius.ReciprocalInputs.FrameEntries inputs fibre) :
    Realization (point := point) (requested := requested) (PSum.inl ⟨one, degree⟩) (ULift.up inputs) :=
  ⟨lowerBound, ceiling, budget, paid, fibre, entries⟩

end ComponentPoint.Realization

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
