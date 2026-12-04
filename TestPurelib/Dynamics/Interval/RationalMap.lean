module

public import Purelib.Dynamics.Interval.RationalMap
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder

/-!
# Pole-clear rational map Period-Three regressions

Verifies the universal quantified `RationalMap.construct` contract over arbitrary
pole-clear rational three-cycle inputs, instantiates certified prime period-1, period-2,
period-3, and period-4 algebraic orbits for the non-polynomial rational map
`f(x) = ((-7/2)x^2 + (13/2)x + 1)/(x^2 + 1)`, and exposes a fast runtime `check : IO Unit`.
-/

namespace TestPurelib.Dynamics.Interval.RationalMap

open Purelib.Dynamics.Interval.RationalMap
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)

/-- Quantified contract: EVERY pole-clear rational 3-cycle `RationalInput` yields a
certified prime period-`n` algebraic orbit with derived realness, modular periodicity,
and exact prime-period divisibility for every `n > 0`. -/
private def universal_rational_period_three_contract (input : RationalInput)
    (n : Nat) (nPos : 0 < n) : RationalPeriodicOrbit input.map n :=
  let _ := input.p1Real
  let _ := input.p2Real
  let orb := construct input n nPos
  let _ := orb.iterate_mod_period
  let _ := orb.period_dvd_of_returns nPos
  orb

/-- Concrete non-polynomial rational map fixed point (`n = 1`). -/
private def example_period1 (_ : Unit := ()) : RationalPeriodicOrbit exampleInput.map 1 :=
  construct exampleInput 1 (by decide)

/-- Concrete non-polynomial rational map prime period-2 orbit (`n = 2`). -/
private def example_period2 (_ : Unit := ()) : RationalPeriodicOrbit exampleInput.map 2 :=
  construct exampleInput 2 (by decide)

/-- Concrete non-polynomial rational map prime period-3 orbit (`n = 3`). -/
private def example_period3 (_ : Unit := ()) : RationalPeriodicOrbit exampleInput.map 3 :=
  construct exampleInput 3 (by decide)

/-- Concrete non-polynomial rational map prime period-4 orbit (`n = 4`). -/
private def example_period4 (_ : Unit := ()) : RationalPeriodicOrbit exampleInput.map 4 :=
  construct exampleInput 4 (by decide)

/-- Fast runtime check exercising exact rational scalar iteration, return-numerator consistency,
and certified period-3 algebraic orbit construction on `exampleMap`. -/
public def check : IO Unit := do
  -- Verify exact scalar 3-cycle `0 → 1 → 2 → 0` on `exampleMap`!
  let y0 := exampleMap.evalScalar 0
  let y1 := exampleMap.evalScalar 1
  let y2 := exampleMap.evalScalar 2
  if y0 != 1 || y1 != 2 || y2 != 0 then
    throw (IO.userError "RationalMap.check: exampleMap 3-cycle mismatch")
  -- Verify homogenized return numerator vanishes at all three points of the 3-cycle.
  let r3 := exampleMap.returnNumerator 3
  if r3.eval 0 != 0 || r3.eval 1 != 0 || r3.eval 2 != 0 then
    throw (IO.userError "RationalMap.check: returnNumerator 3 mismatch")
  -- Construct and force certified period-3 algebraic orbit separation!
  let orb3 := construct exampleInput 3 (by decide)
  let sep01 := orb3.separated 0 1 (by decide) (by decide)
  let sep12 := orb3.separated 1 2 (by decide) (by decide)
  let gap01Pos := match sep01 with
    | .inl s => decide (0 < s.gap)
    | .inr s => decide (0 < s.gap)
  let gap12Pos := match sep12 with
    | .inl s => decide (0 < s.gap)
    | .inr s => decide (0 < s.gap)
  if !gap01Pos || !gap12Pos || orb3.owner.polynomial.isZero then
    throw (IO.userError "RationalMap.check: algebraic period-3 verification failed")

end TestPurelib.Dynamics.Interval.RationalMap
