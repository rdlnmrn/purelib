module

import TestPurelib.Approximation.Gaussian.SortThree
import TestPurelib.Data.List.InsertionSort
import TestPurelib.Data.List.FirstChange
import TestPurelib.Approximation.Gaussian.AlgebraicHornerSign
import TestPurelib.Dynamics.Interval.ThreeCycleCover
import TestPurelib.Polynomial.ClosedInterval
import TestPurelib.Dynamics.Interval.PeriodThreeRuntime
import TestPurelib.Dynamics.Interval.Markov
import TestPurelib.Dynamics.Interval.Stability
import TestPurelib.Dynamics.Interval.Sharkovsky
import TestPurelib.Dynamics.Interval.Entropy
import TestPurelib.Dynamics.Interval.Chaos
import TestPurelib.Dynamics.Interval.RationalMap
import TestPurelib.Dynamics.Interval.AlgebraicCoeff

/-! # Execute the fixed three-channel sorting and period-three regressions -/

open TestPurelib.Approximation.Gaussian
open TestPurelib.Dynamics.Interval

/-- Run the fixed sorting suite or a focused period-three regression mode. -/
public def main (arguments : List String) : IO Unit := do
  match arguments with
  | [] =>
    TestPurelib.Data.List.InsertionSort.check
    TestPurelib.Data.List.FirstChange.check
    SortThree.check
    ThreeCycleCover.check
    AlgebraicHornerSign.check
    TestPurelib.Polynomial.ClosedInterval.check
  | ["period-three"] => do
    PeriodThreeRuntime.checkRawInvalidity
    PeriodThreeRuntime.checkQuadraticPeriods
    PeriodThreeRuntime.checkRepeatedRootAndWrongConjugate
  | ["period-three-four"] => PeriodThreeRuntime.checkQuadraticPeriodFour
  | ["period-three-families"] => PeriodThreeRuntime.checkCubicReflectedAndLogistic
  | ["period-three-extensions"] => do
    Markov.check
    Stability.check
    Sharkovsky.check
    Entropy.check
  | ["period-three-chaos"] => do
    Chaos.check
    RationalMap.check
    AlgebraicCoeff.check
  | _ => throw (IO.userError "expected no arguments or a known focused regression mode")
