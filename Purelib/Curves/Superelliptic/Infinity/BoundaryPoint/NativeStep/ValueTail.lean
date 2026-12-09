module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Fields
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Readings
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Charts.Infinity.Variation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates

/-!
# Paid native value tail

The supplied inputs, unit outputs and q move give the native comparison
used to pay the original quotient tail with its six independent clocks.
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
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

namespace ComponentPoint

section

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  (saved : BoundaryGrid retained neighborhoods higher movementStart)
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (requested : Nat)
  {firstEndpoint lastEndpoint : Subdivision.Endpoint}
  (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
  (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
  (component : Fin prepared.components.components.length)
  (qDegree : Nat.Positive.RootDegree) {qLower qUpper : Rational}
  (budget : ParameterBudget qLower qUpper qDegree)
  (firstSame : first.roots.degree.val = qDegree) (lastSame : last.roots.degree.val = qDegree)
  (firstParameter lastParameter : Canonical)
  (firstParameter_eq : firstParameter = ((saved.occurrences.get source).point firstEndpoint.parameter)⁻¹)
  (lastParameter_eq : lastParameter = ((saved.occurrences.get source).point lastEndpoint.parameter)⁻¹)
  {firstParameterLower : qLower ≤ normSq firstParameter}
  {lastParameterLower : qLower ≤ normSq lastParameter}
  (firstFibre : ParameterBudget.FibreAt budget firstParameter firstParameterLower)
  (lastFibre : ParameterBudget.FibreAt budget lastParameter lastParameterLower)
  (firstOriginal : NativeStep.FrameRead saved coordinates sheet requested first qDegree firstSame
    firstParameter firstParameter_eq firstFibre.original)
  (lastOriginal : NativeStep.FrameRead saved coordinates sheet requested last qDegree lastSame
    lastParameter lastParameter_eq lastFibre.original)
  (moving : Frame.Move firstFibre.frame lastFibre.frame)
  (firstIndex : Fin first.roots.degree.val.value) (candidateIndex : Fin last.roots.degree.val.value)
  (sourceIndex : Fin qDegree.value)
  (sourceIndexRead : NativeStep.IndexRead saved coordinates sheet requested first qDegree
    firstSame firstIndex sourceIndex)
  (targetIndexRead : NativeStep.MoveIndexRead saved coordinates sheet requested last qDegree lastSame
    candidateIndex firstFibre lastFibre moving sourceIndex)
  (firstInput lastInput : GeometricApproximation)
  (firstInput_eq : NativeStep.InputRead saved coordinates sheet requested first firstIndex firstInput)
  (lastInput_eq : NativeStep.InputRead saved coordinates sheet requested last candidateIndex lastInput)
  (firstInside : ∀ stage, (charts.coordinates component).box.Contains (firstInput.sample stage))
  (lastInside : ∀ stage, (charts.coordinates component).box.Contains (lastInput.sample stage))
  (firstApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
  (lastApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation lastInput.toApproximation).name.process)
  (firstOutput : NativeStep.UnitOutput charts component firstInput firstInside)
  (lastOutput : NativeStep.UnitOutput charts component lastInput lastInside)
  (firstValue lastValue : GeometricApproximation)
  (firstValue_eq : NativeStep.UnitValueEquation charts component firstInput firstInside
    firstOutput firstApart firstValue)
  (lastValue_eq : NativeStep.UnitValueEquation charts component lastInput lastInside
    lastOutput lastApart lastValue)

include firstOriginal lastOriginal sourceIndexRead targetIndexRead
  firstInput_eq lastInput_eq firstValue_eq lastValue_eq in
/-- Prepare a native step’s physical value tail and its paid parameter chord.

The two Points identify the same original input/frame labels. Every
numerical input, apartness, unit output, polynomial, coefficient, allowance,
physical bound and slope is a supplied actual cache value. The original
comparison stage and Variation request order retain all six clocks.
-/
def prepareNativeValueTailWithChord
    (physicalCompared : NamedEquivalent firstValue.toApproximation.toNamed
      (Occurrence.Samples.geometric (time := firstEndpoint.parameter) (inside := firstEndpoint.inside)
        first.readings).toApproximation.toNamed)
    (balanced : CoefficientPolynomial) (balanced_eq : balanced = curve.infinityPolynomial curve.infinityBasePower)
    (unitMargin : Rational) (unitMargin_eq : NativeStep.UnitMarginRead charts component unitMargin)
    (spatial residual allowance : Rational)
    (spatial_eq : NativeStep.SpatialRead charts component balanced budget.lower unitMargin spatial)
    (residual_eq : NativeStep.ResidualRead curve.infinityRootPower budget.lower unitMargin residual)
    (allowancePositive : 0 < allowance) (bound slope : Rational)
    (bound_eq : NativeStep.SourceBoundRead saved coordinates sheet bound)
    (slope_eq : NativeStep.SourceSlopeRead saved coordinates sheet slope)
    (paid : NativeStep.SourcePaymentRead spatial residual (Frame.Preparation.margin budget.lower)
      allowance bound slope)
    (displacement : normSq (firstParameter - lastParameter) ≤ allowance)
    (firstStart sourceStart continuedStart lastStart valueStart physicalStart : Nat) :
    (tail : NativeStep.ValueTail (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) lastValue) ×
    {chord : NativeStep.PaidParameterChord firstInput lastInput firstFibre lastFibre moving sourceIndex allowance
      firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt tail.1} := by
  let occurrence := saved.occurrences.get source
  let comparisonReadings := prepareNativeComparisons saved coordinates sheet requested first last qDegree budget
    firstSame lastSame firstParameter lastParameter firstParameter_eq lastParameter_eq
    firstFibre lastFibre firstOriginal lastOriginal moving
    firstIndex candidateIndex sourceIndex sourceIndexRead targetIndexRead
    firstInput lastInput firstInput_eq lastInput_eq
  let sourceOutput := comparisonReadings.sourceOutput.val
  let continuedOutput := comparisonReadings.continuedOutput.val
  have sourceSample : NativeStep.SourceSamples firstFibre sourceIndex sourceOutput :=
    comparisonReadings.sourceOutput.property
  have continuedSample : NativeStep.ContinuedSamples firstFibre lastFibre moving sourceIndex continuedOutput :=
    comparisonReadings.continuedOutput.property
  let sourceCompared := comparisonReadings.sourceCompared
  let targetCompared := comparisonReadings.targetCompared
  let firstPhysical := Mesh.EdgeBank.Entry.Samples.original
    (bank := saved.meshes.refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside occurrence.entry.2 firstEndpoint.inside) first.readings
  let firstPhysicalOutput := Occurrence.Samples.geometric
    (time := firstEndpoint.parameter) (inside := firstEndpoint.inside) first.readings
  have firstPhysical_eq : firstPhysicalOutput = firstPhysical.geometric := Mesh.EdgeBank.Entry.Samples.geometric_eq
    (bank := saved.meshes.refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside occurrence.entry.2 firstEndpoint.inside) first.readings
  let unit := charts.coordinates component
  let lower := min 1 (budget.lower / 4)
  have lowerPositive : 0 < lower := Basic.lt_min (by decide)
    (Field.div_pos_direct budget.lower_positive (by decide))
  have firstRadicand : first.point.val⁻¹ = firstParameter :=
    (congrArg (fun point : Canonical => point⁻¹) first.point.property.1).trans firstParameter_eq.symm
  have lastRadicand : last.point.val⁻¹ = lastParameter :=
    (congrArg (fun point : Canonical => point⁻¹) last.point.property.1).trans lastParameter_eq.symm
  have firstFloor : budget.lower ≤ normSq first.point.val⁻¹ :=
    (budget.lower_eq.trans_le firstParameterLower).trans_eq (congrArg normSq firstRadicand.symm)
  have lastFloor : budget.lower ≤ normSq last.point.val⁻¹ :=
    (budget.lower_eq.trans_le lastParameterLower).trans_eq (congrArg normSq lastRadicand.symm)
  have firstLower (stage : Nat) : lower ≤ normSq (firstInput.sample stage) :=
    (Inputs.sample_lower_of_parameter_floor first.inputs budget.lower firstFloor firstIndex stage).trans_eq
      (congrArg (fun input : GeometricApproximation => normSq (input.sample stage)) firstInput_eq.symm)
  have lastLower (stage : Nat) : lower ≤ normSq (lastInput.sample stage) :=
    (Inputs.sample_lower_of_parameter_floor last.inputs budget.lower lastFloor candidateIndex stage).trans_eq
      (congrArg (fun input : GeometricApproximation => normSq (input.sample stage)) lastInput_eq.symm)
  let preparedTail := Variation.prepareValueTailWithChord curve unit balanced balanced_eq
    unitMargin unitMargin_eq firstInput lastInput firstInside lastInside firstOutput lastOutput firstApart lastApart
    lowerPositive firstLower lastLower ⟨firstValue, firstValue_eq⟩ ⟨lastValue, lastValue_eq⟩
    spatial residual spatial_eq residual_eq firstFibre lastFibre moving sourceIndex
    (Frame.Preparation.margin budget.lower)
    (ParameterBudget.FibreAt.inverseSeparation_margin firstFibre sourceIndex).symm
    sourceOutput continuedOutput sourceSample continuedSample sourceCompared targetCompared firstPhysical
    ⟨firstPhysicalOutput, firstPhysical_eq⟩ physicalCompared bound slope bound_eq slope_eq allowance
    allowancePositive displacement paid
    firstStart sourceStart continuedStart lastStart valueStart physicalStart
  exact ⟨preparedTail.1, ⟨⟨comparisonReadings, preparedTail.2.val⟩, preparedTail.2.property⟩⟩

end

/-- Prepare the original physical value tail from retained scalar, input, unit-output and q-fibre values.

The original endpoint comparisons pay the same shared stage floor and
physical containment of the supplied value stream.
-/
def prepareNativeValueTail :=
  fun {sheets curve prepared charts coefficients rows start retained neighborhoods higher movementStart}
    saved {extra payment source} coordinates sheet requested {firstEndpoint lastEndpoint} first last component
    qDegree {qLower qUpper} budget firstSame lastSame firstParameter lastParameter firstParameter_eq lastParameter_eq
    {firstParameterLower lastParameterLower} firstFibre lastFibre firstOriginal lastOriginal moving
    firstIndex candidateIndex sourceIndex sourceIndexRead targetIndexRead firstInput lastInput firstInput_eq
    lastInput_eq firstInside lastInside firstApart lastApart firstOutput lastOutput firstValue lastValue
    firstValue_eq lastValue_eq physicalCompared balanced balanced_eq unitMargin unitMargin_eq spatial residual
    allowance spatial_eq residual_eq allowancePositive bound slope bound_eq slope_eq paid displacement
    firstStart sourceStart continuedStart lastStart valueStart physicalStart =>
  (@prepareNativeValueTailWithChord sheets curve prepared charts coefficients rows start retained neighborhoods
    higher movementStart saved extra payment source coordinates sheet requested firstEndpoint lastEndpoint
    first last component qDegree qLower qUpper budget firstSame lastSame firstParameter lastParameter
    firstParameter_eq lastParameter_eq firstParameterLower lastParameterLower firstFibre lastFibre firstOriginal
    lastOriginal moving firstIndex candidateIndex sourceIndex sourceIndexRead targetIndexRead firstInput lastInput
    firstInput_eq lastInput_eq firstInside lastInside firstApart lastApart firstOutput lastOutput firstValue
    lastValue firstValue_eq lastValue_eq physicalCompared balanced balanced_eq unitMargin unitMargin_eq spatial
    residual allowance spatial_eq residual_eq allowancePositive bound slope bound_eq slope_eq paid displacement
    firstStart sourceStart continuedStart lastStart valueStart physicalStart).1

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
