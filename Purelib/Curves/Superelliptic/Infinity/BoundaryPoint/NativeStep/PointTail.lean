module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ValueTail
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativePayment
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.AffineEntries
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Comparisons
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Fields
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Readings
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Bounds
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

/-!
# Native tail of retained boundary point entries

The anchor's original component, the selected affine entries and the
retained native payment supply the inputs and clocks for the paid tail.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power (Frame)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)

namespace ComponentPoint

/-- Pay the original native value tail from retained point entries and the same q move.

The original component is read from the supplied anchor. The same cached
entries, input programs, unit outputs and native payment supply every
coefficient and all six independent clocks without preparing another root.
-/
def prepareNativePointTailWithChord
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (requested : Nat)
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    {firstEndpoint lastEndpoint : Subdivision.Endpoint}
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (native : NativePayment anchor degree budget)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (firstFibre : ParameterBudget.Fibre budget parameterAt parameterLower firstEndpoint)
    (lastFibre : ParameterBudget.Fibre budget parameterAt parameterLower lastEndpoint)
    (firstOriginal : NativeStep.OriginalFrame anchor degree degree_eq first budget parameterAt parameter_eq
      parameterLower firstFibre)
    (lastOriginal : NativeStep.OriginalFrame anchor degree degree_eq last budget parameterAt parameter_eq
      parameterLower lastFibre)
    (moving : Frame.Move firstFibre.frame lastFibre.frame)
    (firstPosition candidatePosition :
      Fin (prepared.components.component anchor.position.val.1).2.labels.length)
    (firstLabel : Matching.Label first.roots)
    (firstRaw : EntryFamily first (Matching.position first.matched firstLabel))
    (firstRawRead : EntryReadbacks first (Matching.get first.matched first.label) firstRaw)
    (firstSelected : EntryAtResult first firstLabel firstRaw ⟨anchor.position.val.1, firstPosition⟩)
    (candidateLabel : Matching.Label last.roots)
    (candidateRaw : EntryFamily last (Matching.position last.matched candidateLabel))
    (candidateSelected : EntryAtResult last candidateLabel candidateRaw ⟨anchor.position.val.1, candidatePosition⟩)
    (sourceIndex : Fin degree.value)
    (sourceIndexRead : NativeStep.IndexRead saved coordinates sheet requested first degree
      ((first.roots.degree_eq anchor.roots).trans degree_eq)
      (Roots.nativeIndex first.roots anchor.position.val.1 firstPosition) sourceIndex)
    (targetIndexRead : NativeStep.MoveIndexRead saved coordinates sheet requested last degree
      ((last.roots.degree_eq anchor.roots).trans degree_eq)
      (Roots.nativeIndex last.roots anchor.position.val.1 candidatePosition)
      firstFibre lastFibre moving sourceIndex)
    (displacement : normSq (parameterAt firstEndpoint.parameter - parameterAt lastEndpoint.parameter) ≤
      native.allowance)
    (firstStart sourceStart continuedStart lastStart valueStart physicalStart : Nat) :
    let firstInput := Inputs.parameter first.inputs (Roots.nativeIndex first.roots anchor.position.val.1 firstPosition)
    let lastInput := Inputs.parameter last.inputs (Roots.nativeIndex last.roots anchor.position.val.1 candidatePosition)
    (tail : NativeStep.ValueTail (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) candidateRaw.samples.val) ×
    {chord : NativeStep.PaidParameterChord firstInput lastInput firstFibre lastFibre moving sourceIndex native.allowance
      firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt tail.1} := by
  let occurrence := saved.occurrences.get source
  let component := anchor.position.val.1
  let firstSame := (first.roots.degree_eq anchor.roots).trans degree_eq
  let lastSame := (last.roots.degree_eq anchor.roots).trans degree_eq
  let firstIndex := Roots.nativeIndex first.roots component firstPosition
  let candidateIndex := Roots.nativeIndex last.roots component candidatePosition
  let firstInput := Inputs.parameter first.inputs firstIndex
  let lastInput := Inputs.parameter last.inputs candidateIndex
  let firstOutput := first.inputs.get component firstPosition
  let lastOutput := last.inputs.get component candidatePosition
  let firstApart := Inputs.apart first.inputs firstIndex
  let lastApart := Inputs.apart last.inputs candidateIndex
  let firstValue := firstRaw.samples.val
  let lastValue := candidateRaw.samples.val
  have firstValue_eq : firstValue = Infinity.valueSamples curve firstInput firstApart firstOutput.geometric :=
    firstSelected.property.2.symm.trans firstSelected.val.samples.property
  have lastValue_eq : lastValue = Infinity.valueSamples curve lastInput lastApart lastOutput.geometric :=
    candidateSelected.property.2.symm.trans candidateSelected.val.samples.property
  let firstCompared := first.valueAgreement.transport
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) firstRawRead.1.symm) rfl
  let physicalCompared := firstRaw.valueEquivalent.symm.trans firstCompared
  let unitPreparation := Inputs.preparation anchor.inputs component anchor.position.val.2
  let unitMargin := unitPreparation.sourceSeparation.val.margin
  have unitMargin_eq := congrArg (fun certificate => certificate.margin) unitPreparation.sourceSeparation.property
  let spatial := native.1.val.val.1
  let residual := native.1.val.val.2
  let allowance := native.allowance
  have spatialRead : NativeStep.SpatialRead charts component retained.polynomial.val budget.lower unitMargin spatial :=
    native.spatial_eq
  have residualRead : NativeStep.ResidualRead curve.infinityRootPower budget.lower unitMargin residual :=
    native.residual_eq
  let inverse := coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)
  let bound := inverse.state.localOwner.clearance.bound
  let slope := denseLipschitzBound (Power.Gaussian.rootPolynomial 0 curve.rootDegree) inverse.state.box
  have slopeRead : NativeStep.SourceSlopeRead saved coordinates sheet slope :=
    RootIsolation.Power.Bounds.denseLipschitzBound_polynomial_eq 0
      (curve.polynomial.eval occurrence.entry.1.first) curve.rootDegree inverse.state.box
  have paid : NativeStep.SourcePaymentRead spatial residual (Frame.Preparation.margin budget.lower)
      allowance bound slope := native.allowance_paid.trans_eq native.uniform_eq
  let preparedTail := prepareNativeValueTailWithChord saved coordinates sheet requested first last component
    degree budget
    firstSame lastSame (parameterAt firstEndpoint.parameter) (parameterAt lastEndpoint.parameter)
    (parameter_eq firstEndpoint.parameter) (parameter_eq lastEndpoint.parameter)
    firstFibre lastFibre firstOriginal lastOriginal moving firstIndex candidateIndex sourceIndex
    sourceIndexRead targetIndexRead firstInput lastInput rfl rfl
    (Inputs.inside first.inputs firstIndex component) (Inputs.inside last.inputs candidateIndex component)
    firstApart lastApart firstOutput lastOutput firstValue lastValue firstValue_eq lastValue_eq physicalCompared
    retained.polynomial.val retained.polynomial.property unitMargin unitMargin_eq
    spatial residual allowance spatialRead residualRead native.allowance_positive bound slope rfl slopeRead paid
    displacement firstStart sourceStart continuedStart lastStart valueStart physicalStart
  exact preparedTail

/-- Prepare the original native value tail from retained point entries and the same q move. -/
def prepareNativePointTail :=
  fun {sheets curve prepared charts coefficients rows start retained neighborhoods higher movementStart}
    saved {extra payment source} coordinates sheet requested anchor degree degree_eq {firstEndpoint lastEndpoint}
    first last budget native parameterAt parameter_eq parameterLower firstFibre lastFibre firstOriginal lastOriginal
    moving firstPosition candidatePosition firstLabel firstRaw firstRawRead firstSelected candidateLabel candidateRaw
    candidateSelected sourceIndex sourceIndexRead targetIndexRead displacement firstStart sourceStart continuedStart
    lastStart valueStart physicalStart =>
  (@prepareNativePointTailWithChord sheets curve prepared charts coefficients rows start retained neighborhoods
    higher movementStart saved extra payment source coordinates sheet requested anchor degree degree_eq
    firstEndpoint lastEndpoint first last budget native parameterAt parameter_eq parameterLower firstFibre lastFibre
    firstOriginal lastOriginal moving firstPosition candidatePosition firstLabel firstRaw firstRawRead firstSelected
    candidateLabel candidateRaw candidateSelected sourceIndex sourceIndexRead targetIndexRead displacement
    firstStart sourceStart continuedStart lastStart valueStart physicalStart).1

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
