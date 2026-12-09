module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Readings
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeLabels
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.SourceComparison
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Realization
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Paired endpoint comparisons of a native move

The supplied q move identifies the actual continued root. The two
comparisons retain the original certified outputs and their sample readbacks.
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
open Purelib.Riemann.RootContinuation

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  (saved : BoundaryGrid retained neighborhoods higher movementStart)
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (requested : Nat)

/-- Compose the moved root's retained comparison chain through its original endpoint name identity.

The four supplied comparison values retain their original right-associated
composition. The scalar equality changes only the final link's source
name. This constructor requests no comparison, sample or preparation.
-/
private def composeTargetComparisons
    {outputName continuedName preparedName originalName savedName inputName : Name.Basic.Named}
    (continued : NamedEquivalent outputName continuedName)
    (selected : NamedEquivalent continuedName preparedName)
    (preparedOriginal : NamedEquivalent preparedName originalName)
    (savedInput : NamedEquivalent savedName inputName)
    (sameOriginal : originalName = savedName) : NamedEquivalent outputName inputName :=
  continued.trans (selected.trans (preparedOriginal.trans
    (savedInput.transport sameOriginal.symm rfl)))

/-- Compare a supplied continued output with the original occurrence through its actual retained coherent value.

The original output comparison is reversed and then composed with the
certificate's same saved-value comparison. The supplied coherent-value
equality transports only that original target name.
-/
private def composeContinuedComparisons
    {certificateName outputName : Name.Basic.Named} {originalValue : CoherentNamed}
    (certificateToOutput : NamedEquivalent certificateName outputName)
    (actual : CoherentNamed) (certificateToActual : NamedEquivalent certificateName actual.name)
    (sameValue : actual = originalValue) : NamedEquivalent outputName originalValue.name :=
  (certificateToOutput.symm.trans certificateToActual).transport rfl (congrArg CoherentNamed.name sameValue)

namespace NativeStep

/-- The exact sample readback of an actual retained source geometric output. -/
@[expose] def SourceSamples
    {qLower qUpper : Rational} {qDegree : Nat.Positive.RootDegree}
    {qBudget : ParameterBudget qLower qUpper qDegree}
    {firstParameter : Canonical}
    {firstParameterLower : qLower ≤ normSq firstParameter}
    (firstFibre : ParameterBudget.FibreAt qBudget firstParameter firstParameterLower)
    (index : Fin qDegree.value) (output : GeometricApproximation) : Prop :=
  ∀ stage, output.sample stage =
    (CoherentRoot.approximation (firstFibre.frame.owners index).2).sample stage

/-- The exact sample readback of the same move row's retained continued geometric output. -/
@[expose] def ContinuedSamples
    {qLower qUpper : Rational} {qDegree : Nat.Positive.RootDegree}
    {qBudget : ParameterBudget qLower qUpper qDegree}
    {firstParameter lastParameter : Canonical}
    {firstParameterLower : qLower ≤ normSq firstParameter}
    {lastParameterLower : qLower ≤ normSq lastParameter}
    (firstFibre : ParameterBudget.FibreAt qBudget firstParameter firstParameterLower)
    (lastFibre : ParameterBudget.FibreAt qBudget lastParameter lastParameterLower)
    (moving : Frame.Move firstFibre.frame lastFibre.frame) (index : Fin qDegree.value)
    (output : GeometricApproximation) : Prop :=
  ∀ stage, output.sample stage =
    (CoherentRoot.approximation (moving.row index).continued.2).sample stage

/-- The original target native-index cast reads the same stored move's selected label. -/
@[expose] def MoveIndexRead
    {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree)
    (index : Fin entry.roots.degree.val.value)
    {qLower qUpper : Rational}
    {qBudget : ParameterBudget qLower qUpper degree}
    {firstParameter lastParameter : Canonical}
    {firstParameterLower : qLower ≤ normSq firstParameter}
    {lastParameterLower : qLower ≤ normSq lastParameter}
    (firstFibre : ParameterBudget.FibreAt qBudget firstParameter firstParameterLower)
    (lastFibre : ParameterBudget.FibreAt qBudget lastParameter lastParameterLower)
    (moving : Frame.Move firstFibre.frame lastFibre.frame) (sourceIndex : Fin degree.value) : Prop :=
  Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value) same) index =
    moving.targetIndex sourceIndex

/-- An actual continued geometric root output compared with the supplied target input. -/
private def TargetReadingComparison (output input : GeometricApproximation) : Type _ :=
  NamedEquivalent output.toApproximation.toNamed
    (CoherentNamed.ofApproximation input.toApproximation).name

/-- The same q outputs and comparisons indexed by the two supplied geometric input values.

Only the actual inputs, q fibres, move and native q label occur in this exact
view. Point ownership remains in the separately supplied scalar input
readbacks; the product retains every original output and comparison.
-/
@[expose] def ComparisonReadings
    (firstInput lastInput : GeometricApproximation)
    {qLower qUpper : Rational} {qDegree : Nat.Positive.RootDegree}
    {qBudget : ParameterBudget qLower qUpper qDegree}
    {firstParameter lastParameter : Canonical}
    {firstParameterLower : qLower ≤ normSq firstParameter}
    {lastParameterLower : qLower ≤ normSq lastParameter}
    (firstFibre : ParameterBudget.FibreAt qBudget firstParameter firstParameterLower)
    (lastFibre : ParameterBudget.FibreAt qBudget lastParameter lastParameterLower)
    (moving : Frame.Move firstFibre.frame lastFibre.frame) (sourceIndex : Fin qDegree.value) : Type _ :=
  (sourceOutput : {value : GeometricApproximation // SourceSamples firstFibre sourceIndex value}) ×
    (continuedOutput : {value : GeometricApproximation // ContinuedSamples firstFibre lastFibre moving
      sourceIndex value}) ×
    (NamedEquivalent (CoherentNamed.ofApproximation firstInput.toApproximation).name
        sourceOutput.val.toApproximation.toNamed ×
      NamedEquivalent continuedOutput.val.toApproximation.toNamed
        (CoherentNamed.ofApproximation lastInput.toApproximation).name)

namespace ComparisonReadings

variable {firstInput lastInput : GeometricApproximation}
  {qLower qUpper : Rational} {qDegree : Nat.Positive.RootDegree}
  {qBudget : ParameterBudget qLower qUpper qDegree}
  {firstParameter lastParameter : Canonical}
  {firstParameterLower : qLower ≤ normSq firstParameter}
  {lastParameterLower : qLower ≤ normSq lastParameter}
  {firstFibre : ParameterBudget.FibreAt qBudget firstParameter firstParameterLower}
  {lastFibre : ParameterBudget.FibreAt qBudget lastParameter lastParameterLower}
  {moving : Frame.Move firstFibre.frame lastFibre.frame} {sourceIndex : Fin qDegree.value}

/-- Original geometric root output at the source fibre with its sample identity. -/
@[expose] def sourceOutput
    (readings : ComparisonReadings firstInput lastInput firstFibre lastFibre moving sourceIndex) :
    {value : GeometricApproximation // SourceSamples firstFibre sourceIndex value} :=
  readings.1

/-- Continued geometric root output along the move with its sample identity. -/
@[expose] def continuedOutput
    (readings : ComparisonReadings firstInput lastInput firstFibre lastFibre moving sourceIndex) :
    {value : GeometricApproximation // ContinuedSamples firstFibre lastFibre moving sourceIndex value} :=
  readings.2.1

/-- Named equivalence between the first input and the source root output. -/
@[expose] def sourceCompared
    (readings : ComparisonReadings firstInput lastInput firstFibre lastFibre moving sourceIndex) :
    NamedEquivalent (CoherentNamed.ofApproximation firstInput.toApproximation).name
      readings.sourceOutput.val.toApproximation.toNamed :=
  readings.2.2.1

/-- Named equivalence between the continued root output and the last input. -/
@[expose] def targetCompared
    (readings : ComparisonReadings firstInput lastInput firstFibre lastFibre moving sourceIndex) :
    NamedEquivalent readings.continuedOutput.val.toApproximation.toNamed
      (CoherentNamed.ofApproximation lastInput.toApproximation).name :=
  readings.2.2.2

end ComparisonReadings

end NativeStep

/-- Compose the target Point comparison from the same continued reading and saved q row.

The original target classification, original-frame comparison and target
Point comparison keep their right-associated orientations. The actual
row, continued cache and input are supplied values; no selection,
continuation, preparation or finite request occurs here.
-/
private def prepareNativeTargetComparison
    {lastEndpoint : Subdivision.Endpoint}
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (qDegree : Nat.Positive.RootDegree)
    {qLower qUpper : Rational} {qBudget : ParameterBudget qLower qUpper qDegree}
    (lastSame : last.roots.degree.val = qDegree)
    {firstParameter : Canonical} (lastParameter : Canonical)
    (lastParameter_eq : lastParameter = ((saved.occurrences.get source).point lastEndpoint.parameter)⁻¹)
    {firstParameterLower : qLower ≤ normSq firstParameter}
    {lastParameterLower : qLower ≤ normSq lastParameter}
    (firstFibre : ParameterBudget.FibreAt qBudget firstParameter firstParameterLower)
    (lastFibre : ParameterBudget.FibreAt qBudget lastParameter lastParameterLower)
    {sourceIndex : Fin qDegree.value} (row : Frame.MoveRow firstFibre.frame lastFibre.frame sourceIndex)
    (lastOriginal : NativeStep.FrameRead saved coordinates sheet requested last qDegree lastSame
      lastParameter lastParameter_eq lastFibre.original)
    (candidateIndex : Fin last.roots.degree.val.value)
    (targetIndexRead : NativeStep.IndexRead saved coordinates sheet requested last qDegree lastSame
      candidateIndex row.selected.index)
    (lastInput : GeometricApproximation)
    (lastInput_eq : NativeStep.InputRead saved coordinates sheet requested last candidateIndex lastInput)
    (continuedCertificate : CoherentRoot.CertifiedName row.continued.2)
    (continuedOutput : GeometricApproximation)
    (continuedOutput_eq : continuedOutput = continuedCertificate.geometric)
    (continuedNamed :
      (value : {actual : CoherentNamed // actual = row.continued.value lastFibre.original.1}) ×
      NamedEquivalent continuedCertificate.value.name value.val.name) :
    NativeStep.TargetReadingComparison continuedOutput lastInput := by
  let targetIndex := row.selected.index
  have lastOriginalName := original_name last qDegree lastSame lastParameter lastParameter_eq
    lastFibre.original lastOriginal candidateIndex targetIndex targetIndexRead
  let continuedToRoot := composeContinuedComparisons
    (continuedCertificate.geometric_agreesWith continuedOutput
      (fun stage => congrArg (fun actual : GeometricApproximation => actual.sample stage)
        continuedOutput_eq))
    continuedNamed.1.val continuedNamed.2 continuedNamed.1.property
  let targetCompared := composeTargetComparisons continuedToRoot row.selected.equivalent
    (lastFibre.original_equivalent targetIndex).symm
    (last.realization.original_equivalent candidateIndex).symm lastOriginalName
  have lastInputName : NativeStep.InputNameRead saved coordinates sheet requested last candidateIndex lastInput :=
    input_names lastInput_eq
  exact targetCompared.transport rfl lastInputName.symm

/-- Materialize the original paired q comparisons over the supplied scalar budget and endpoint values.

The degree, budget, parameter values and prepared fibres are retained value
arguments. Exact Point/frame/index/input readbacks identify the same cached
endpoints; no parameter function, global bound or anchor Point is rebuilt.
The two endpoint comparison helpers retain their original associations.
-/
def prepareNativeComparisons
    {firstEndpoint lastEndpoint : Subdivision.Endpoint}
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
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
    (targetIndexRead : NativeStep.MoveIndexRead saved coordinates sheet requested last qDegree
      lastSame candidateIndex firstFibre lastFibre moving sourceIndex)
    (firstInput lastInput : GeometricApproximation)
    (firstInput_eq : NativeStep.InputRead saved coordinates sheet requested first firstIndex firstInput)
    (lastInput_eq : NativeStep.InputRead saved coordinates sheet requested last candidateIndex lastInput) :
    NativeStep.ComparisonReadings firstInput lastInput firstFibre lastFibre moving sourceIndex := by
  let row := moving.row sourceIndex
  have targetIndex_eq : row.selected.index = moving.targetIndex sourceIndex := rfl
  let original := firstFibre.frame.owners sourceIndex
  let continued := row.continued
  have firstDegree : 0 < (Power.Gaussian.rootPolynomial firstParameter qDegree).natDegree := by
    rewrite [Power.Gaussian.rootPolynomial_degree]
    exact qDegree.positive
  have lastDegree : 0 < (Power.Gaussian.rootPolynomial lastParameter qDegree).natDegree := by
    rewrite [Power.Gaussian.rootPolynomial_degree]
    exact qDegree.positive
  let sourceCertificate := CoherentRoot.certifiedName original.2 firstDegree
  let continuedCertificate := CoherentRoot.certifiedName continued.2 lastDegree
  let sourceOutput := sourceCertificate.geometric
  let continuedOutput := continuedCertificate.geometric
  let sourceNamed := RootIsolation.Power.Occurrence.prepareValue firstFibre.original.1 original sourceCertificate
  let continuedNamed := RootIsolation.Power.Occurrence.prepareValue lastFibre.original.1 continued
    continuedCertificate
  let sourceCompared := prepareNativeSourceComparison saved coordinates sheet requested first
    qDegree (qBudget := budget) firstSame firstParameter
    firstParameter_eq firstFibre firstOriginal firstIndex sourceIndex sourceIndexRead
    firstInput firstInput_eq sourceCertificate sourceOutput rfl sourceNamed
  let targetCompared := prepareNativeTargetComparison saved coordinates sheet requested last
    qDegree (qBudget := budget) lastSame lastParameter
    lastParameter_eq firstFibre lastFibre row lastOriginal candidateIndex
    (targetIndex_eq.trans targetIndexRead.symm) lastInput lastInput_eq
      continuedCertificate continuedOutput rfl continuedNamed
  have sourceSample : NativeStep.SourceSamples firstFibre sourceIndex sourceOutput := by
    intro stage
    change sourceCertificate.approximation.sample stage = (CoherentRoot.approximation original.2).sample stage
    exact congrArg (fun approximation => approximation.sample stage) sourceCertificate.approximation_eq
  have continuedSample : NativeStep.ContinuedSamples firstFibre lastFibre moving sourceIndex continuedOutput := by
    intro stage
    change continuedCertificate.approximation.sample stage = (CoherentRoot.approximation continued.2).sample stage
    exact congrArg (fun approximation => approximation.sample stage) continuedCertificate.approximation_eq
  exact ⟨⟨sourceOutput, sourceSample⟩, ⟨continuedOutput, continuedSample⟩, sourceCompared, targetCompared⟩

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
