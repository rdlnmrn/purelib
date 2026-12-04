module

import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Dynamics.Rational.BracketCycle
import Purelib.Dynamics.Rational.RationalMap
import Purelib.Dynamics.Rational.Sharkovsky

/-!
# Regressions for purely rational Sharkovsky forcing and rational maps

Checks:
1. Quantified `sharkovsky_orbit` and `sharkovsky_orbit_ge` contracts over `ℚ[X]`.
2. Concrete `quad29Over16` Sharkovsky orbits (`periods 4, 5` bypassing Morton's obstruction).
3. Positive-denominator rational-map Period-Three theorem (`exampleRatMap_orbit`).
-/

namespace TestPurelib.Dynamics.Rational.Sharkovsky

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Interval.Sharkovsky (SharkovskyGt SharkovskyGe)
open Purelib.Dynamics.Rational.BracketCycle (RatCycleInput)
open Purelib.Dynamics.Rational.OrbitBracket (RatPeriodicBracket)
open Purelib.Dynamics.Rational.PeriodThree (quad29Over16)
open Purelib.Dynamics.Rational.RationalMap
  (RatMap RatMapThreeCover ratMap_periodThree_orbit ratMap_orbitOfThreeCycle
   exampleRatMap exampleRatMap_orbit)
open Purelib.Dynamics.Rational.Sharkovsky
  (sharkovsky_orbit sharkovsky_orbit_ge quad29Over16_period4 quad29Over16_period5)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Quantified strict Sharkovsky contract over `ℚ[X]`. -/
theorem sharkovsky_orbit_contract {P : CoordinatePolynomial} {m n : Nat}
    (ci : RatCycleInput P m) (hGt : SharkovskyGt m n) :
    let orb : RatPeriodicBracket P n := sharkovsky_orbit hGt ci
    orb.bracket.lower ≤ orb.bracket.upper :=
  (sharkovsky_orbit hGt ci).bracket.valid

/-- Quantified reflexive Sharkovsky contract over `ℚ[X]` (uniform `RatPeriodicBracket P n`). -/
theorem sharkovsky_orbit_ge_contract {P : CoordinatePolynomial} {m n : Nat}
    (ci : RatCycleInput P m) (hGe : SharkovskyGe m n) :
    let orb : RatPeriodicBracket P n := sharkovsky_orbit_ge hGe ci
    orb.bracket.lower ≤ orb.bracket.upper :=
  (sharkovsky_orbit_ge hGe ci).bracket.valid

/-- Quantified rational-map Period-Three contract for any `RatMapThreeCover R`, including
`k`-step dyadic refinement halving width by `2^k`. -/
theorem ratMap_periodThree_contract {R : RatMap} (tc : RatMapThreeCover R)
    (n k : Nat) (hn : 0 < n) :
    let orb := ratMap_periodThree_orbit tc n hn
    let ref := orb.refineSteps k
    ref.refined.bracket.Refines orb.bracket ∧
      ref.refined.bracket.width * (2 : Rational) ^ k = orb.bracket.width := by
  intro orb ref
  exact ⟨ref.refines, ref.widthEq⟩

/-- Quantified unordered rational-map 3-cycle contract (requiring only `x0 ≠ x1` and
`PosDenomOn` the convex hull). -/
theorem ratMap_orbitOfThreeCycle_contract {R : RatMap} (x0 x1 x2 : Rational)
    (h01 : x0 ≠ x1)
    (hf0 : R.eval x0 = x1) (hf1 : R.eval x1 = x2) (hf2 : R.eval x2 = x0)
    (hPos : R.PosDenomOn ⟨min x0 (min x1 x2), max x0 (max x1 x2),
      (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩)
    (n : Nat) (hn : 0 < n) :
    let orb := ratMap_orbitOfThreeCycle x0 x1 x2 h01 hf0 hf1 hf2 hPos n hn
    orb.bracket.lower ≤ orb.bracket.upper :=
  (ratMap_orbitOfThreeCycle x0 x1 x2 h01 hf0 hf1 hf2 hPos n hn).bracket.valid

/-- Runtime check for `quad29Over16` Sharkovsky periods `4, 5` and `exampleRatMap` periods `1..4`
with dyadic refinement. -/
public def check : IO Unit := do
  let p4 := quad29Over16_period4
  let p5 := quad29Over16_period5
  unless p4.bracket.lower ≤ p4.bracket.upper && p5.bracket.lower ≤ p5.bracket.upper do
    throw (IO.userError "quad29Over16 Sharkovsky period 4/5 brackets invalid")
  let ref4 := p4.refineSteps 2
  unless ref4.refined.bracket.width * (4 : Rational) = p4.bracket.width do
    throw (IO.userError "quad29Over16 Sharkovsky period 4 refinement mismatch")
  for n in [1, 2, 3, 4] do
    if hn : 0 < n then
      let orb := exampleRatMap_orbit n hn
      let ref := orb.refineSteps 2
      unless ref.refined.bracket.lower ≤ ref.refined.bracket.upper do
        throw (IO.userError s!"exampleRatMap period {n}: invalid refined bracket")
      unless ref.refined.bracket.width * (4 : Rational) = orb.bracket.width do
        throw (IO.userError s!"exampleRatMap period {n}: width did not scale by 2^2")

end TestPurelib.Dynamics.Rational.Sharkovsky
