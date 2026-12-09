module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativePayment
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeLabels
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.AffineEntries
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Fields
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.PointTail
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.TargetAgreement
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Preparation of one native boundary step

The original signed points and saved q move supply the candidate tail,
its physical comparison and both native-index readbacks.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentPoint

/-- Prepare a native step and the paid parameter discrepancy on both actual selected endpoints.

Both Points retain their original roots, complete Inputs, matchings,
observations, signed samples and frame realizations. The component evidence
comes from the original branch payment, while the spatial receipt is the
same q word's eta payment. The operation composes the three original
ownership comparisons, constructs the finite candidate-value tail inside
the original source box, and applies original inverse uniqueness and
paired-image injectivity. It creates no root isolation, q continuation,
ordinary matching, component selection or dyadic word.
-/
def prepareNativeStepWithChord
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
    (firstComponent : first.component = anchor.component) (lastComponent : last.component = anchor.component)
    (displacement : normSq (parameterAt firstEndpoint.parameter - parameterAt lastEndpoint.parameter) ≤
      native.allowance)
    (firstStart sourceStart continuedStart lastStart valueStart physicalStart : Nat) :
    (step : NativeStep anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving) ×
    {chord : NativeStep.PaidParameterChord first.boundaryParameter last.boundaryParameter firstFibre lastFibre moving
      (first.nativeIndex degree ((first.roots.degree_eq anchor.roots).trans degree_eq)) native.allowance
      firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt step.floor} := by
  let occurrence := saved.occurrences.get source
  let component := anchor.position.val.1
  have anchorComponent : anchor.component = component := anchor.position_component.symm
  let firstPosition := first.positionAt component (firstComponent.trans anchorComponent)
  let lastPosition := last.positionAt component (lastComponent.trans anchorComponent)
  let firstLabel := first.label
  let lastLabel := last.label
  let firstRaw := Matching.get first.matched firstLabel
  let lastRaw := Matching.get last.matched lastLabel
  let firstSelected := first.entryAt firstLabel firstRaw ⟨component, firstPosition.val⟩
    (first.selected_position.trans firstPosition.property)
  let lastSelected := last.entryAt lastLabel lastRaw ⟨component, lastPosition.val⟩
    (last.selected_position.trans lastPosition.property)
  let lastIndex := last.roots.nativeIndex component lastPosition.val
  let firstSame := (first.roots.degree_eq anchor.roots).trans degree_eq
  let lastSame := (last.roots.degree_eq anchor.roots).trans degree_eq
  let sourceIndex := first.nativeIndex degree firstSame
  let targetIndex := moving.targetIndex sourceIndex
  let actualTarget := Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value) lastSame.symm)
    targetIndex
  let candidatePosition := Fin.cast (last.roots.degree.property.trans
    (prepared.components.component_length component).symm) actualTarget
  let candidateIndex := last.roots.nativeIndex component candidatePosition
  let targetPosition : Position prepared.components.decomposition := ⟨component, candidatePosition⟩
  let candidateLabel := Matching.labelAt last.matched targetPosition
  let candidateRaw := Matching.get last.matched candidateLabel
  have candidateRead : Matching.position last.matched candidateLabel = targetPosition :=
    Matching.position_labelAt last.matched targetPosition
  let candidateSelected := last.entryAt candidateLabel candidateRaw targetPosition candidateRead
  have sourceIndexRead := first.nativeIndex_position degree firstSame _ firstPosition.property
  have targetIndexRead :
      Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value) lastSame) candidateIndex =
        targetIndex := by
    apply Fin.ext
    rfl
  let paidTail := prepareNativePointTailWithChord saved coordinates sheet requested anchor degree degree_eq
      first last budget native
      parameterAt parameter_eq parameterLower firstFibre lastFibre firstOriginal lastOriginal moving
      firstPosition.val candidatePosition firstLabel firstRaw ⟨rfl, rfl⟩ firstSelected
      candidateLabel candidateRaw candidateSelected sourceIndex sourceIndexRead targetIndexRead displacement
      firstStart sourceStart continuedStart lastStart valueStart physicalStart
  let lastValue := candidateRaw.samples.val
  have targetAgreement :
      {_comparison : NamedEquivalent lastValue.toApproximation.toNamed
        (Occurrence.Samples.geometric (time := lastEndpoint.parameter) (inside := lastEndpoint.inside)
          last.readings).toApproximation.toNamed // candidateIndex = lastIndex} :=
    prepareNativeTargetAgreement saved coordinates sheet requested last component candidatePosition lastPosition.val
      lastLabel lastRaw ⟨rfl, rfl⟩ lastSelected candidateLabel candidateRaw candidateSelected lastValue rfl
      paidTail.1
  let preparedTail := paidTail.1
  let floor := preparedTail.1
  let tail := preparedTail.2.val
  have tail_eq : tail = lastValue.tail floor := preparedTail.2.property.1
  let names : Name.Basic.Named × Name.Basic.Named :=
    ⟨lastValue.toApproximation.toNamed,
      (Occurrence.Samples.geometric (time := lastEndpoint.parameter) (inside := lastEndpoint.inside)
        last.readings).toApproximation.toNamed⟩
  have names_eq : NativeStep.NamesRead anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving names := rfl
  let valueAgreement : NamedEquivalent names.1 names.2 := targetAgreement.val
  have indices : candidateIndex = lastIndex := targetAgreement.property
  have lastIndexRead := last.nativeIndex_position degree lastSame _ lastPosition.property
  have nativeEqual : targetIndex = last.nativeIndex degree lastSame :=
    targetIndexRead.symm.trans
      ((congrArg (Fin.cast (congrArg (fun value : Nat.Positive.RootDegree => value.value) lastSame))
        indices).trans lastIndexRead.symm)
  let step := NativeStep.ofValuesWithFloor anchor degree degree_eq first last budget parameterAt parameterLower
    firstFibre lastFibre moving
    floor tail tail_eq preparedTail.2.property.2 names names_eq valueAgreement targetIndex rfl nativeEqual
  let chord := NativeStep.PaidParameterChord.atSelectedPoints first last
    ⟨component, firstPosition.val⟩ ⟨component, lastPosition.val⟩ firstPosition.property lastPosition.property
    candidateIndex indices step.property paidTail.2
  exact ⟨step.val, chord⟩

/-- Prepare the original native step from the same signed Points, finite requests and q move. -/
def prepareNativeStep :=
  fun {sheets curve prepared charts coefficients rows start retained neighborhoods higher movementStart}
    saved {extra payment source} coordinates sheet requested anchor degree degree_eq {firstEndpoint lastEndpoint}
    first last budget native parameterAt parameter_eq parameterLower firstFibre lastFibre firstOriginal lastOriginal
    moving firstComponent lastComponent displacement firstStart sourceStart continuedStart lastStart valueStart
    physicalStart =>
  (@prepareNativeStepWithChord sheets curve prepared charts coefficients rows start retained neighborhoods higher
    movementStart saved extra payment source coordinates sheet requested anchor degree degree_eq firstEndpoint
    lastEndpoint first last budget native parameterAt parameter_eq parameterLower firstFibre lastFibre firstOriginal
    lastOriginal moving firstComponent lastComponent displacement firstStart sourceStart continuedStart lastStart
    valueStart physicalStart).1

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
