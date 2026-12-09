module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Riemann.RootContinuation.CoherentRoot

/-! # Paid parameter chord of one original infinity root move -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Variation

open Purelib.Data
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.RootIsolation.Power.Frame.Preparation (Budget)
open Purelib.Riemann.RootContinuation

set_option genInjectivity false in
/-- The two finite endpoint comparisons and residual searches of one native parameter move.

The original endpoints and the source and continued root programs keep
four independent requested starts. The source search pays the same
inverse derivative threshold in addition to its half allowance.
-/
public structure ParameterChord (firstInput sourceOutput continuedOutput lastInput : GeometricApproximation)
    (sourceScale continuedScale threshold allowance : Rational)
    (firstStart sourceStart continuedStart lastStart : Nat) where
  /-- The original first parameter program compared with the actual move source. -/
  first : Comparison firstInput.toApproximation sourceOutput.toApproximation firstStart sourceStart allowance
  /-- The actual continued program compared with the original last parameter program. -/
  last : Comparison continuedOutput.toApproximation lastInput.toApproximation continuedStart lastStart allowance
  /-- The original source residual and derivative-threshold search. -/
  sourceRequest : Selection sourceScale first.rightIndex (min threshold (allowance / 2))
  /-- The original continued residual search. -/
  continuedRequest : Selection continuedScale last.leftIndex (allowance / 2)

namespace ParameterChord

/-- All four comparisons and residual searches are paid at this common lower stage. -/
public abbrev CoveredAt {firstInput sourceOutput continuedOutput lastInput : GeometricApproximation}
    {sourceScale continuedScale threshold allowance : Rational}
    {firstStart sourceStart continuedStart lastStart : Nat}
    (paid : ParameterChord firstInput sourceOutput continuedOutput lastInput
      sourceScale continuedScale threshold allowance firstStart sourceStart continuedStart lastStart)
    (floor : Nat) : Prop :=
  paid.first.leftIndex ≤ floor ∧ paid.sourceRequest.stage ≤ floor ∧
    paid.continuedRequest.stage ≤ floor ∧ paid.last.rightIndex ≤ floor

variable {lower upper : Rational} {degree : Nat.Positive.RootDegree} {budget : Budget lower upper degree}
  {firstParameter lastParameter : Canonical}
  {firstLower : lower ≤ normSq firstParameter} {lastLower : lower ≤ normSq lastParameter}

set_option cleanup.letToHave false in
/-- Bound the parameter samples of an original move at four independently paid stages.

The source and continued samples are read from the supplied move's own
root tracks. Both finite endpoint comparisons and the derivative
request come from the one retained payment.
-/
public theorem gap_le
    (firstFibre : Budget.FibreAt budget firstParameter firstLower)
    (lastFibre : Budget.FibreAt budget lastParameter lastLower)
    (move : Move firstFibre.frame lastFibre.frame) (index : Fin degree.value)
    {firstInput sourceOutput continuedOutput lastInput : GeometricApproximation}
    {allowance : Rational} {firstStart sourceStart continuedStart lastStart : Nat}
    (paid : ParameterChord firstInput sourceOutput continuedOutput lastInput
      (firstFibre.frame.owners index).2.residualScale (move.row index).continued.2.residualScale
      (Budget.FibreAt.inverseSeparation firstFibre index).threshold allowance
      firstStart sourceStart continuedStart lastStart)
    (firstIndex sourceIndex continuedIndex lastIndex : Nat)
    (firstLater : paid.first.leftIndex ≤ firstIndex) (sourceLater : paid.sourceRequest.stage ≤ sourceIndex)
    (continuedLater : paid.continuedRequest.stage ≤ continuedIndex) (lastLater : paid.last.rightIndex ≤ lastIndex)
    (sourceSample : sourceOutput.sample sourceIndex =
      (CoherentRoot.approximation (firstFibre.frame.owners index).2).sample sourceIndex)
    (continuedSample : continuedOutput.sample continuedIndex =
      (CoherentRoot.approximation (move.row index).continued.2).sample continuedIndex) :
    normSq (firstInput.sample firstIndex - lastInput.sample lastIndex) ≤
      2 * (allowance + 2 *
        (16 * (normSq (firstParameter - lastParameter) +
          quarterRadius (firstFibre.frame.owners index).2.residualScale sourceIndex +
          quarterRadius (move.row index).continued.2.residualScale continuedIndex) /
          (Budget.FibreAt.inverseSeparation firstFibre index).margin + allowance)) := by
  have derivative := (paid.sourceRequest.later_accurate sourceLater).le.trans (Basic.min_le_left _ _)
  exact Budget.FibreAt.compared_move_readings_bound firstFibre lastFibre move index
    firstInput sourceOutput continuedOutput lastInput paid.first paid.last
    firstIndex sourceIndex continuedIndex lastIndex firstLater (paid.sourceRequest.lower.trans sourceLater)
    (paid.continuedRequest.lower.trans continuedLater) lastLater sourceSample continuedSample derivative

end ParameterChord
end Purelib.Curves.Superelliptic.Charts.Infinity.Variation
