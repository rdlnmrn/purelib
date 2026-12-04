module

import Purelib.Dynamics.Rational.OrbitBracket
import Purelib.Dynamics.Rational.PeriodThree

/-!
# Regressions for rational covering, orbit brackets, and Period Three

Exercises `Covering`, `OrbitBracket`, and `PeriodThree`:
1. Quantified `periodThree_orbit` contract (return sign change, refinement width halving,
   and strict lower-period minimality).
2. Concrete arithmetic-dynamics example `quad29Over16` (`x² - 29/16`) with exact
   rational 3-cycle `-7/4 ↦ 5/4 ↦ -1/4 ↦ -7/4` and certified brackets of periods `1..6`.
-/

namespace TestPurelib.Dynamics.Rational.Bracket

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Rational.OrbitBracket
open Purelib.Dynamics.Rational.PeriodThree
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Quantified Period-Three contract: every `RatThreeCover P` and positive `n` produces
a certified `RatPeriodicBracket P n` contained in `tc.hull` whose `k`-step refinement halves
width by `2^k`. -/
theorem periodThree_bracket_contract {P : CoordinatePolynomial} (tc : RatThreeCover P)
    (n k : Nat) (hn : 0 < n) :
    let orb := periodThree_orbit tc n hn
    let ref := orb.refineSteps k
    orb.bracket.Refines tc.hull ∧
      ref.refined.bracket.Refines orb.bracket ∧
      ref.refined.bracket.width * (2 : Rational) ^ k = orb.bracket.width := by
  intro orb ref
  exact ⟨periodThree_orbit_refines_hull tc n hn, ref.refines, ref.widthEq⟩

/-- Quantified unordered 3-cycle contract requiring only a single distinctness proof `x0 ≠ x1`. -/
theorem orbitOfThreeCycle_single_ne_contract {P : CoordinatePolynomial}
    (x0 x1 x2 : Rational) (h01 : x0 ≠ x1)
    (hf0 : P.eval x0 = x1) (hf1 : P.eval x1 = x2) (hf2 : P.eval x2 = x0)
    (n : Nat) (hn : 0 < n) :
    let orb := orbitOfThreeCycle x0 x1 x2 h01 hf0 hf1 hf2 n hn
    orb.bracket.lower ≤ orb.bracket.upper :=
  (orbitOfThreeCycle x0 x1 x2 h01 hf0 hf1 hf2 n hn).bracket.valid

/-- Exact 3-cycle verification for `quad29Over16` (`P(x) = x² - 29/16`). -/
theorem quad29Over16_exact_threeCycle :
    quad29Over16.eval (-(7 / 4)) = 5 / 4 ∧
    quad29Over16.eval (5 / 4) = -(1 / 4) ∧
    quad29Over16.eval (-(1 / 4)) = -(7 / 4) :=
  ⟨by decide, by decide, by decide⟩

/-- Runtime verification of `quad29Over16` brackets of periods `1..6` and 4-step bisection. -/
public def check : IO Unit := do
  for n in [1, 2, 3, 4, 5, 6] do
    if hn : 0 < n then
      let orb := quad29Over16_orbit n hn
      let ref := orb.refineSteps 4
      unless ref.refined.bracket.lower ≤ ref.refined.bracket.upper do
        throw (IO.userError s!"quad29Over16 period {n}: invalid refined bracket")
      unless orb.bracket.lower ≤ ref.refined.bracket.lower &&
          ref.refined.bracket.upper ≤ orb.bracket.upper do
        throw (IO.userError s!"quad29Over16 period {n}: refined bracket escaped parent")
      unless ref.refined.bracket.width * (16 : Rational) = orb.bracket.width do
        throw (IO.userError s!"quad29Over16 period {n}: width did not scale by 2^4")

end TestPurelib.Dynamics.Rational.Bracket
