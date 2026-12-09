module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Comparisons
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.RootIsolation.Power.Frame.Move

/-! # Finite named parameter payment on one actual native step -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint.NativeStep

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.RootIsolation.Power.Frame.Preparation (Budget)

variable {lower upper : Rational} {degree : Nat.Positive.RootDegree} {budget : Budget lower upper degree}
  {firstParameter lastParameter : Canonical}
  {firstLower : lower ≤ normSq firstParameter} {lastLower : lower ≤ normSq lastParameter}

/-- Retain both named endpoint comparisons and one finite payment on the same native root move.

The original paired comparison supplies both actual root programs and
sample identities. The finite comparisons and their residual requests
keep the four independent starting stages of the original value-tail payment.
-/
@[expose] public def PaidParameterChord (firstInput lastInput : GeometricApproximation)
    (firstFibre : Budget.FibreAt budget firstParameter firstLower)
    (lastFibre : Budget.FibreAt budget lastParameter lastLower)
    (move : Move firstFibre.frame lastFibre.frame) (index : Fin degree.value)
    (allowance : Rational) (firstStart sourceStart continuedStart lastStart : Nat) : Type _ :=
  (readings : ComparisonReadings firstInput lastInput firstFibre lastFibre move index) ×
    Variation.ParameterChord firstInput readings.sourceOutput.val readings.continuedOutput.val lastInput
      (firstFibre.frame.owners index).2.residualScale (move.row index).continued.2.residualScale
      (Budget.FibreAt.inverseSeparation firstFibre index).threshold allowance
      firstStart sourceStart continuedStart lastStart

set_option cleanup.letToHave false in
/-- The same paid move bounds the discrepancy between its original parameter readings.

Each requested reading uses its own paid clock. The supplied move fixes
both original root programs and the margin in the estimate.
-/
public theorem PaidParameterChord.gap_le
    (firstFibre : Budget.FibreAt budget firstParameter firstLower)
    (lastFibre : Budget.FibreAt budget lastParameter lastLower)
    (move : Move firstFibre.frame lastFibre.frame) (index : Fin degree.value)
    {firstInput lastInput : GeometricApproximation}
    {allowance : Rational} {firstStart sourceStart continuedStart lastStart : Nat}
    (paid : PaidParameterChord firstInput lastInput firstFibre lastFibre move index allowance
      firstStart sourceStart continuedStart lastStart)
    (firstIndex sourceIndex continuedIndex lastIndex : Nat)
    (firstLater : paid.2.first.leftIndex ≤ firstIndex) (sourceLater : paid.2.sourceRequest.stage ≤ sourceIndex)
    (continuedLater : paid.2.continuedRequest.stage ≤ continuedIndex)
    (lastLater : paid.2.last.rightIndex ≤ lastIndex) :
    normSq (firstInput.sample firstIndex - lastInput.sample lastIndex) ≤
      2 * (allowance + 2 *
        (16 * (normSq (firstParameter - lastParameter) +
          quarterRadius (firstFibre.frame.owners index).2.residualScale sourceIndex +
          quarterRadius (move.row index).continued.2.residualScale continuedIndex) /
          (Budget.FibreAt.inverseSeparation firstFibre index).margin + allowance)) :=
  paid.2.gap_le firstFibre lastFibre move index firstIndex sourceIndex continuedIndex lastIndex
    firstLater sourceLater continuedLater lastLater (paid.1.sourceOutput.property sourceIndex)
    (paid.1.continuedOutput.property continuedIndex)

/-- Read the same retained parameter payment under exact identities of its two endpoint programs.

The two names, finite comparisons and all selected stages are transported
with the programs. Both root outputs and the original move stay fixed.
-/
private def castInputs
    {firstFibre : Budget.FibreAt budget firstParameter firstLower}
    {lastFibre : Budget.FibreAt budget lastParameter lastLower}
    {move : Move firstFibre.frame lastFibre.frame} {index : Fin degree.value}
    {firstInput lastInput firstSelected lastSelected : GeometricApproximation}
    {allowance : Rational} {firstStart sourceStart continuedStart lastStart floor : Nat}
    (firstRead : firstInput = firstSelected) (lastRead : lastInput = lastSelected)
    (paid : {chord : PaidParameterChord firstInput lastInput firstFibre lastFibre move index allowance
      firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt floor}) :
    {chord : PaidParameterChord firstSelected lastSelected firstFibre lastFibre move index allowance
      firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt floor} := by
  cases firstRead
  cases lastRead
  exact paid


section SelectedPoints

open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {firstEndpoint lastEndpoint : Subdivision.Endpoint}

/-- Retag one paid chord to the two original selected boundary parameter programs.

The remembered positions identify the original signed inputs. The moved
candidate uses the original target-agreement index equality to reach the
last Point. The supplied floor identity preserves the prior stage payment.
-/
public def PaidParameterChord.atSelectedPoints
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (firstPosition lastPosition : Position prepared.components.decomposition)
    (firstSelected : first.position.val = firstPosition) (lastSelected : last.position.val = lastPosition)
    (candidate : Fin last.roots.degree.val.value)
    (candidateRead : candidate = Roots.nativeIndex last.roots lastPosition.1 lastPosition.2)
    {firstFibre : Budget.FibreAt budget firstParameter firstLower}
    {lastFibre : Budget.FibreAt budget lastParameter lastLower}
    {move : Move firstFibre.frame lastFibre.frame} {index : Fin degree.value}
    {allowance : Rational} {firstStart sourceStart continuedStart lastStart beforeFloor afterFloor : Nat}
    (floorRead : afterFloor = beforeFloor)
    (paid : {chord : PaidParameterChord
      (Inputs.parameter first.inputs (Roots.nativeIndex first.roots firstPosition.1 firstPosition.2))
      (Inputs.parameter last.inputs candidate) firstFibre lastFibre move index allowance
      firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt beforeFloor}) :
    {chord : PaidParameterChord first.boundaryParameter last.boundaryParameter firstFibre lastFibre move index allowance
      firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt afterFloor} := by
  let firstAt (position : Position prepared.components.decomposition) :=
    Inputs.parameter first.inputs (Roots.nativeIndex first.roots position.1 position.2)
  let lastAt (position : Position prepared.components.decomposition) :=
    Inputs.parameter last.inputs (Roots.nativeIndex last.roots position.1 position.2)
  have firstRead : firstAt firstPosition = first.boundaryParameter :=
    (congrArg firstAt (first.selected_position.trans firstSelected)).symm
  have lastRead : Inputs.parameter last.inputs candidate = last.boundaryParameter :=
    (congrArg (Inputs.parameter last.inputs) candidateRead).trans
      (congrArg lastAt (last.selected_position.trans lastSelected)).symm
  cases floorRead
  exact castInputs firstRead lastRead paid

end SelectedPoints

end BoundaryGrid.ComponentPoint.NativeStep
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
