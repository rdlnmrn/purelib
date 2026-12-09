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
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeLabels
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Realization
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Source comparison of a native boundary step

The certified source output reads the supplied occurrence's original frame,
root label and geometric input through their retained name identities.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget

namespace ComponentPoint

/-- Join the original input comparison to its retained prepared occurrence through the same name equality.

Both supplied operational comparisons remain actual values. The scalar
original-name equality changes only the first target before their same
transitive composition.
-/
private def composeSourceToPrepared
    {inputName originalName preparedOriginalName preparedName : Name.Basic.Named}
    (inputOriginal : NamedEquivalent inputName originalName)
    (sameOriginal : preparedOriginalName = originalName)
    (originalPrepared : NamedEquivalent preparedOriginalName preparedName) :
    NamedEquivalent inputName preparedName :=
  (inputOriginal.transport rfl sameOriginal.symm).trans originalPrepared

/-- Compare the original input to the supplied geometric output through its same retained coherent value.

The original coherent-value equality supplies only scalar name transport.
The two certificate comparisons keep their original directions and their
right-associated composition; no comparison request or sample is computed.
-/
private def composeSourceComparisons
    {inputName certificateName outputName : Name.Basic.Named} {originalValue : CoherentNamed}
    (sourceToPrepared : NamedEquivalent inputName originalValue.name)
    (actual : CoherentNamed) (sameValue : actual = originalValue)
    (certificateToActual : NamedEquivalent certificateName actual.name)
    (certificateToOutput : NamedEquivalent certificateName outputName) :
    NamedEquivalent inputName outputName :=
  (sourceToPrepared.transport rfl (congrArg CoherentNamed.name sameValue.symm)).trans
    (certificateToActual.symm.trans certificateToOutput)

/-- Compose the source Point comparison from its actual cached q reading and geometric input.

Only this endpoint Point and the supplied q fibre occur. The original
source-to-prepared association, certified-name comparison and exact input
name transport are retained without any preparation or finite request.
-/
def prepareNativeSourceComparison
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (requested : Nat)
    {firstEndpoint : Subdivision.Endpoint}
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (qDegree : Nat.Positive.RootDegree)
    {qLower qUpper : Rational} {qBudget : ParameterBudget qLower qUpper qDegree}
    (firstSame : first.roots.degree.val = qDegree)
    (firstParameter : Canonical)
    (firstParameter_eq : firstParameter = ((saved.occurrences.get source).point firstEndpoint.parameter)⁻¹)
    {firstParameterLower : qLower ≤ normSq firstParameter}
    (firstFibre : ParameterBudget.FibreAt qBudget firstParameter firstParameterLower)
    (firstOriginal : NativeStep.FrameRead saved coordinates sheet requested first qDegree firstSame
      firstParameter firstParameter_eq firstFibre.original)
    (firstIndex : Fin first.roots.degree.val.value) (sourceIndex : Fin qDegree.value)
    (sourceIndexRead : NativeStep.IndexRead saved coordinates sheet requested first qDegree
      firstSame firstIndex sourceIndex)
    (firstInput : GeometricApproximation)
    (firstInput_eq : NativeStep.InputRead saved coordinates sheet requested first firstIndex firstInput)
    (sourceCertificate : CoherentRoot.CertifiedName (firstFibre.frame.owners sourceIndex).2)
    (sourceOutput : GeometricApproximation) (sourceOutput_eq : sourceOutput = sourceCertificate.geometric)
    (sourceNamed :
      (value : {actual : CoherentNamed // actual =
        (firstFibre.frame.owners sourceIndex).value firstFibre.original.1}) ×
      NamedEquivalent sourceCertificate.value.name value.val.name) :
    NativeStep.SourceReadingComparison firstInput sourceOutput := by
  have firstOriginalName := original_name first qDegree firstSame firstParameter firstParameter_eq
    firstFibre.original firstOriginal firstIndex sourceIndex sourceIndexRead
  let sourceToPrepared := composeSourceToPrepared
    (first.realization.original_equivalent firstIndex) firstOriginalName
    (firstFibre.original_equivalent sourceIndex)
  let sourceCompared := composeSourceComparisons sourceToPrepared sourceNamed.1.val sourceNamed.1.property
    sourceNamed.2 (sourceCertificate.geometric_agreesWith sourceOutput
      (fun stage => congrArg (fun actual : GeometricApproximation => actual.sample stage)
        sourceOutput_eq))
  have firstInputName : NativeStep.InputNameRead saved coordinates sheet requested first firstIndex firstInput :=
    input_names firstInput_eq
  exact sourceCompared.transport firstInputName.symm rfl

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
