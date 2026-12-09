module

public import Purelib.RootIsolation.Power.Frame.Preparation.Segment
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Comparison
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples

/-! Constant-target inverse samples compare through their same retained
frame moves. Supplied geometric outputs remain actual arguments, while
pointwise readbacks retain the independently prepared inverse families. -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.FibreAt.Coordinates

open Purelib.RootIsolation.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial}
  {ambient otherAmbient : Box} {start finish otherStart otherFinish : Gaussian.Basic.Canonical}
  {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
  {otherSegment : Geometry.ClearPath.ClearSegment polynomial otherAmbient otherStart otherFinish}
  {budget : Budget segment degree} {other : Budget otherSegment degree}
  {a b c : Gaussian.Basic.Canonical}
  {aLower : segment.clearanceBound ≤ Gaussian.Norm.Basic.normSq a}
  {bLower : otherSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq b}
  {cLower : otherSegment.clearanceBound ≤ Gaussian.Norm.Basic.normSq c}

/-- Actual saved inverse outputs agree when their original moves select the same target occurrence.

The two source fibres, coordinate families, geometric outputs and their
constant-displacement laws remain separate actual values. Only equality of
the selected target labels identifies their common original root program.
-/
def equivalent_at_common_target
    (first : Preparation.Budget.FibreAt budget a aLower) (middle : Preparation.Budget.FibreAt other b bLower)
    (last : Preparation.Budget.FibreAt other c cLower)
    (firstCoordinates : ScalarBudget.FibreAt.Coordinates first)
    (middleCoordinates : ScalarBudget.FibreAt.Coordinates middle)
    (firstIndex middleIndex : Fin degree.value)
    {firstInput middleInput : GeometricApproximation}
    {firstInside : ∀ stage,
      (firstCoordinates.inverse firstIndex).fibre.box.Contains (firstInput.sample stage)}
    {middleInside : ∀ stage,
      (middleCoordinates.inverse middleIndex).fibre.box.Contains (middleInput.sample stage)}
    (firstSamples : Track.Inverse.Neighborhood.CoordinateSamples
      (firstCoordinates.inverse firstIndex) firstInput firstInside)
    (middleSamples : Track.Inverse.Neighborhood.CoordinateSamples
      (middleCoordinates.inverse middleIndex) middleInput middleInside)
    (firstOutput : {value : GeometricApproximation // value = firstSamples.geometric})
    (middleOutput : {value : GeometricApproximation // value = middleSamples.geometric})
    (firstConstant : ∀ stage, firstInput.sample stage = c - a)
    (middleConstant : ∀ stage, middleInput.sample stage = c - b)
    (firstMove : Move first.frame last.frame) (middleMove : Move middle.frame last.frame)
    (selected : firstMove.targetIndex firstIndex = middleMove.targetIndex middleIndex) :
    NamedEquivalent (CoherentNamed.ofApproximation firstOutput.val.toApproximation).name
      (CoherentNamed.ofApproximation middleOutput.val.toApproximation).name := by
  let firstCompared := firstCoordinates.move_equivalent firstMove firstIndex
    firstSamples firstConstant firstOutput
  let middleCompared := middleCoordinates.move_equivalent middleMove middleIndex
    middleSamples middleConstant middleOutput
  have targetNames := congrArg (fun index : Fin degree.value =>
    ((last.frame.owners index).value last.original.1).name) selected
  exact firstCompared.trans (middleCompared.transport (Eq.refl _) targetNames.symm).symm

/-- An actual retained two-move route compares saved inverse outputs at the same constant target.

The intermediate incoming sheet is identified by its original first move.
Independent-budget composition then identifies the direct target label;
both original inverse comparisons retain their own finite request budgets.
-/
def equivalent_after_move
    (first : Preparation.Budget.FibreAt budget a aLower) (middle : Preparation.Budget.FibreAt other b bLower)
    (last : Preparation.Budget.FibreAt other c cLower)
    (firstCoordinates : ScalarBudget.FibreAt.Coordinates first)
    (middleCoordinates : ScalarBudget.FibreAt.Coordinates middle)
    (firstIndex middleIndex : Fin degree.value)
    {firstInput middleInput : GeometricApproximation}
    {firstInside : ∀ stage,
      (firstCoordinates.inverse firstIndex).fibre.box.Contains (firstInput.sample stage)}
    {middleInside : ∀ stage,
      (middleCoordinates.inverse middleIndex).fibre.box.Contains (middleInput.sample stage)}
    (firstSamples : Track.Inverse.Neighborhood.CoordinateSamples
      (firstCoordinates.inverse firstIndex) firstInput firstInside)
    (middleSamples : Track.Inverse.Neighborhood.CoordinateSamples
      (middleCoordinates.inverse middleIndex) middleInput middleInside)
    (firstOutput : {value : GeometricApproximation // value = firstSamples.geometric})
    (middleOutput : {value : GeometricApproximation // value = middleSamples.geometric})
    (firstConstant : ∀ stage, firstInput.sample stage = c - a)
    (middleConstant : ∀ stage, middleInput.sample stage = c - b)
    (firstMove : Move first.frame middle.frame) (middleMove : Move middle.frame last.frame)
    (direct : Move first.frame last.frame)
    (incoming : firstMove.targetIndex firstIndex = middleIndex)
    (targetLower : segment.clearanceBound ≤ Gaussian.Norm.Basic.normSq c)
    (sourceUpper : Gaussian.Norm.Basic.normSq a ≤ other.upper)
    (middleUpper : Gaussian.Norm.Basic.normSq b ≤ budget.upper) :
    NamedEquivalent (CoherentNamed.ofApproximation firstOutput.val.toApproximation).name
      (CoherentNamed.ofApproximation middleOutput.val.toApproximation).name := by
  have composed := Preparation.Budget.FibreAt.move_targetIndex_comp_independent first middle last
    firstMove middleMove direct targetLower sourceUpper middleUpper firstIndex
  have selected : direct.targetIndex firstIndex = middleMove.targetIndex middleIndex :=
    composed.symm.trans (congrArg middleMove.targetIndex incoming)
  exact equivalent_at_common_target first middle last firstCoordinates middleCoordinates
    firstIndex middleIndex firstSamples middleSamples firstOutput middleOutput
    firstConstant middleConstant direct middleMove selected

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.FibreAt.Coordinates

end
