module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord
import Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord.Preparation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates

/-! # Repay the same native endpoint programs at a separately requested tolerance -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint.NativeStep

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.RootIsolation.Power.Frame.Preparation (Budget)

variable {lower upper : Rational} {degree : RootDegree} {budget : Budget lower upper degree}
  {firstParameter lastParameter : Canonical}
  {firstLower : lower ≤ normSq firstParameter} {lastLower : lower ≤ normSq lastParameter}

/-- Choose a new finite observation tolerance for the same retained native endpoint comparisons.

The original signed chart programs and their named equivalences are
reused. Only their two finite comparisons and residual search payments
are selected again at the separately requested accuracy.
-/
public def PaidParameterChord.repay
    {firstFibre : Budget.FibreAt budget firstParameter firstLower}
    {lastFibre : Budget.FibreAt budget lastParameter lastLower}
    {move : Move firstFibre.frame lastFibre.frame} {index : Fin degree.value}
    {firstInput lastInput : GeometricApproximation} {allowance : Rational}
    {firstStart sourceStart continuedStart lastStart : Nat}
    (paid : PaidParameterChord firstInput lastInput firstFibre lastFibre move index allowance
      firstStart sourceStart continuedStart lastStart)
    (target : Rational) (positive : 0 < target) :
    PaidParameterChord firstInput lastInput firstFibre lastFibre move index target
      firstStart sourceStart continuedStart lastStart :=
  let readings := paid.1
  let source := (firstFibre.frame.owners index).2
  let continued := (move.row index).continued.2
  let separation := Budget.FibreAt.inverseSeparation firstFibre index
  ⟨readings, Variation.ParameterChord.prepare firstInput readings.sourceOutput.val readings.continuedOutput.val
    lastInput readings.sourceCompared readings.targetCompared source.residualScale continued.residualScale
    separation.threshold target
    source.residualScale_nonneg continued.residualScale_nonneg separation.threshold_pos positive
    firstStart sourceStart continuedStart lastStart⟩

end BoundaryGrid.ComponentPoint.NativeStep
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
