module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Finite comparisons on the same retained power-root move

The two original track residuals pay independent finite clocks. Their
later samples satisfy the same derivative-scaled displacement bound
through the actual continued q track in the original source box.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent NamedEquivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.Power.Frame
open Purelib.RootIsolation
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)

variable {lowerBound upperCeiling : Rational} {degree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget lowerBound upperCeiling degree} {parameter nextParameter : Canonical}
  {lower : lowerBound ≤ normSq parameter} {nextLower : lowerBound ≤ normSq nextParameter}

/-- Pay the original source and continued samples of a saved move at independent finite stages.

The original source approximation is read from the retained prepared
cache. The other approximation is the same track used by the move's
stored target selection. The residual allowances determine the two clocks,
while the original displacement and same derivative margin determine
the strict comparison bound.
-/
def compareMoveReadings
    (first : FibreAt budget parameter lower) (last : FibreAt budget nextParameter nextLower)
    (move : Move first.frame last.frame) (index : Fin degree.value)
    (firstStart nextStart : Nat) (allowance : Rational) (positive : 0 < allowance) :
    Comparison (first.preparedCache index).approximation.val
      (CoherentRoot.approximation (move.row index).continued.2)
      firstStart nextStart
      (16 * (normSq (parameter - nextParameter) + allowance + allowance) /
        (FibreAt.inverseSeparation first index).margin) := by
  let cached := first.preparedCache index
  let original := (first.frame.owners index).2
  let continued := (move.row index).continued.2
  let separation := FibreAt.inverseSeparation first index
  let sourceAllowance := min allowance separation.threshold
  have sourcePositive := Basic.lt_min positive separation.threshold_pos
  let sourceScale := cached.residualScale.val
  let nextScale := continued.residualScale
  have sourceNonnegative : 0 ≤ sourceScale :=
    Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) cached.residualScale.property)
      (CoherentRoot.residualScale_nonneg (rootPolynomial parameter degree) (first.frame.owners index).1 original)
  have nextNonnegative : 0 ≤ nextScale :=
    CoherentRoot.residualScale_nonneg (rootPolynomial nextParameter degree) (move.row index).continued.1 continued
  let sourceFloor := Search.firstQuarterBelow sourceScale firstStart sourceAllowance
  let nextFloor := Search.firstQuarterBelow nextScale nextStart allowance
  have sourcePaid := Search.firstQuarterBelow_accurate sourceScale sourceNonnegative
    firstStart sourceAllowance sourcePositive
  have nextPaid := Search.firstQuarterBelow_accurate nextScale nextNonnegative nextStart allowance positive
  refine ⟨sourceFloor, nextFloor, Search.firstQuarterBelow_ge _ _ _, Search.firstQuarterBelow_ge _ _ _, ?_⟩
  intro sourceIndex nextIndex sourceLater nextLater
  have sourceSmall : quarterRadius sourceScale sourceIndex < sourceAllowance :=
    (quarterRadius_antitone sourceNonnegative sourceLater).trans_lt sourcePaid
  have nextSmall : quarterRadius nextScale nextIndex < allowance :=
    (quarterRadius_antitone nextNonnegative nextLater).trans_lt nextPaid
  have sourceRead := congrArg (fun value : Rational => quarterRadius value sourceIndex)
    cached.residualScale.property
  have derivativePaid : quarterRadius original.residualScale sourceIndex ≤ separation.threshold :=
    sourceRead.symm.trans_le (sourceSmall.le.trans (Basic.min_le_right allowance separation.threshold))
  have firstRead := congrArg (fun approximation : CoherentRoot.Approximation => approximation.sample sourceIndex)
    cached.approximation_eq
  have estimate := move_readings_bound first last move index sourceIndex nextIndex
    (cached.approximation.val.sample sourceIndex)
    ((CoherentRoot.approximation continued).sample nextIndex) firstRead rfl derivativePaid
  have firstSmall := sourceRead.symm.trans_lt
    (sourceSmall.trans_le (Basic.min_le_left allowance separation.threshold))
  let displacement := normSq (parameter - nextParameter)
  have sumSmall : displacement + quarterRadius original.residualScale sourceIndex + quarterRadius nextScale nextIndex <
      displacement + allowance + allowance :=
    Arithmetic.add_lt_add_direct (Arithmetic.add_lt_add_left_direct firstSmall displacement) nextSmall
  have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 16) sumSmall
  have inversePositive := Field.inv_pos_direct separation.margin_pos
  have strict := Arithmetic.mul_lt_mul_of_pos_right_direct scaled inversePositive
  exact estimate.trans_lt strict

/-- Read the continued mover's agreement with the original target cache selected by that same row. -/
private def continuedToOriginal
    (first : FibreAt budget parameter lower) (last : FibreAt budget nextParameter nextLower)
    (move : Move first.frame last.frame) (index : Fin degree.value) :
    NamedEquivalent (CoherentRoot.approximation (move.row index).continued.2).toNamed
      (last.originalCache (move.targetIndex index)).approximation.val.toNamed :=
  let row := move.row index
  let selected := move.targetIndex index
  let actual := last.frame.owners selected
  let preparedCache := last.preparedCache selected
  let rawRead := congrArg (fun approximation : CoherentRoot.Approximation => approximation.toNamed)
    preparedCache.approximation_eq
  let sourceRead := Power.Track.root_equivalent_named last.original.1 row.continued.2
  let targetRead := Power.Track.root_equivalent_named last.original.1 actual.2
  sourceRead.symm.trans (row.selected.equivalent.trans
    ((targetRead.transport rfl rawRead.symm).trans (last.rawComparison selected).symm))

/-- Compare the actual original endpoint caches using the same retained local root move.

The original-to-prepared comparisons, the move's continued track and its
stored target index determine the finite request. The positive residual
and endpoint requests pay their own independent clocks. Both endpoints
are the original numerical caches, so later consumers carry the same
source and selected target rather than a repaired root program.
-/
def compareOriginalMoveReadings
    (first : FibreAt budget parameter lower) (last : FibreAt budget nextParameter nextLower)
    (move : Move first.frame last.frame) (index : Fin degree.value)
    (firstStart sourceStart continuedStart lastStart : Nat)
    (residual firstAccuracy lastAccuracy : Rational)
    (residualPositive : 0 < residual) (firstPositive : 0 < firstAccuracy) (lastPositive : 0 < lastAccuracy) :
    Comparison (first.originalCache index).approximation.val
      (last.originalCache (move.targetIndex index)).approximation.val firstStart lastStart
      (2 * (firstAccuracy + 2 *
        (16 * (normSq (parameter - nextParameter) + residual + residual) /
          (FibreAt.inverseSeparation first index).margin + lastAccuracy))) := by
  let firstOriginal := (first.originalCache index).approximation.val
  let firstPrepared := (first.preparedCache index).approximation.val
  let continued := CoherentRoot.approximation (move.row index).continued.2
  let lastOriginal := (last.originalCache (move.targetIndex index)).approximation.val
  let sourceEq : Equivalent firstOriginal firstPrepared :=
    ((Equivalent.toNamed_sampling firstOriginal).symm.trans (first.rawComparison index)).trans
      (Equivalent.toNamed_sampling firstPrepared)
  let targetEq : Equivalent continued lastOriginal :=
    ((Equivalent.toNamed_sampling continued).symm.trans (continuedToOriginal first last move index)).trans
      (Equivalent.toNamed_sampling lastOriginal)
  let source := sourceEq.compare firstStart sourceStart firstAccuracy firstPositive
  let movement := compareMoveReadings first last move index sourceStart continuedStart residual residualPositive
  let target := targetEq.compare continuedStart lastStart lastAccuracy lastPositive
  exact source.trans (movement.trans target)

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt
