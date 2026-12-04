module

import Purelib.Dynamics.Rational.BracketCycle
import Purelib.Dynamics.Rational.Covering
import Purelib.Dynamics.Rational.Spread
import Purelib.NumberTheory.Prime.Basic

/-!
# Regressions for spread-polynomial chaos and finite-field periodicity (Route C)

Checks:
1. Quantified characteristic-free periodicity criterion `spreadTwo_periodic_iff_mod_pm_one`.
2. Concrete finite-field cycles of `S₂(s) = 4s(1 - s)`:
   - `𝔽₁₁` period-2 (`7 ↦ 8 ↦ 7`),
   - `𝔽₁₃` heptagon period-3 (`2 ↦ 5 ↦ 11 ↦ 2`),
   - `𝔽₁₉` nonagon period-3 (`3 ↦ 14 ↦ 13 ↦ 3`) and pentagon period-2 (`9 ↦ 16 ↦ 9`).
3. Route A bridge over `ℚ`: heptagon cubic sign change on `[3/16, 1/5]` and all-periods
   rational brackets for `spread2Poly`.
-/

namespace TestPurelib.Dynamics.Rational.Spread

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Field.Finite
open Purelib.Data.Function (iterateMap)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Interval.Entropy (fib)
open Purelib.Dynamics.Rational.BracketCycle (absDiff)
open Purelib.Dynamics.Rational.Covering (iterPoly)
open Purelib.Dynamics.Rational.Spread
open Purelib.Polynomial.Recurrence.Spread.Basic (spreadPolynomial)
open Purelib.Polynomial.Recurrence.Spread.FiniteResidue.Period (gohPeriod)
open Purelib.Polynomial.Recurrence.Spread.Orbit.Basic (HasSpreadOrder)

/-- Quantified characteristic-free exact periodicity contract for `S₂` (all `d ≥ 2`). -/
theorem spreadTwo_order_periodicity_contract {K : Type*} [ExplicitField K] [DecidableEq K]
    (twoNe : (2 : K) ≠ 0) {d : Nat} (hd : 2 ≤ d) {s : K} (hOrd : HasSpreadOrder s d)
    (n : Nat) :
    iterateMap (spreadPolynomial 2) n s = s ↔ (2 ^ n % d = 1 ∨ 2 ^ n % d = d - 1) :=
  spreadTwo_periodic_iff_mod_pm_one twoNe hd hOrd n

/-- Quantified prime-residue `±1 mod gohPeriod p` periodicity contract for `S₂`. -/
theorem spreadTwo_prime_residue_pm_one_contract {K : Type*} [ExplicitField K] [DecidableEq K]
    (p r n : Nat) (hp : Purelib.NumberTheory.Prime p) (hpZero : (p : K) = 0)
    (twoNe : (2 : K) ≠ 0)
    (hMod : 2 ^ n % gohPeriod p = 1 ∨ 2 ^ n % gohPeriod p = gohPeriod p - 1) :
    iterateMap (spreadPolynomial 2) n (r : K) = (r : K) :=
  spreadTwo_prime_residue_period p r n hp hpZero twoNe hMod

/-- Exact `2 ^ (k + 1)` 2-branch horseshoe cardinality for `S₄ = S₂^[2]`. -/
theorem spread4Poly_horseshoe_contract (k : Nat) :
    (spread4Poly_separatedFamily k).points.length = 2 ^ (k + 1) :=
  spread4Poly_separatedFamily_length k

/-- Summary theorem certifying the `𝔽₁₁`, `𝔽₁₃`, and `𝔽₁₉` finite-field cycles. -/
theorem finiteField_cycles_verified :
    iterateMap (spreadPolynomial 2) 2 spreadTwo_f11_period2.point = spreadTwo_f11_period2.point ∧
    iterateMap (spreadPolynomial 2) 3 spreadTwo_f13_period3.point = spreadTwo_f13_period3.point ∧
    iterateMap (spreadPolynomial 2) 3 spreadTwo_f19_period3.point = spreadTwo_f19_period3.point ∧
    iterateMap (spreadPolynomial 2) 2 spreadTwo_f19_period2.point = spreadTwo_f19_period2.point ∧
    (spreadPolynomial 2 (2 : Thirteen.Element) = 5 ∧
     spreadPolynomial 2 (5 : Thirteen.Element) = 11 ∧
     spreadPolynomial 2 (11 : Thirteen.Element) = 2) ∧
    (spreadPolynomial 2 (3 : Nineteen.Element) = 14 ∧
     spreadPolynomial 2 (14 : Nineteen.Element) = 13 ∧
     spreadPolynomial 2 (13 : Nineteen.Element) = 3) :=
  ⟨spreadTwo_f11_period2.fixed, spreadTwo_f13_period3.fixed,
   spreadTwo_f19_period3.fixed, spreadTwo_f19_period2.fixed,
   spreadTwo_f13_orbit_values, spreadTwo_f19_orbit_values⟩

/-- Runtime verification of finite-field cycles and `ℚ` spread-map brackets/entropy. -/
public def check : IO Unit := do
  unless spreadTwo_f11_period2.point = (7 : Eleven.Element) &&
      iterateMap (spreadPolynomial 2) 2 (7 : Eleven.Element) = 7 &&
      iterateMap (spreadPolynomial 2) 1 (7 : Eleven.Element) ≠ 7 do
    throw (IO.userError "𝔽₁₁ period-2 cycle check failed")
  unless spreadTwo_f13_period3.point = (2 : Thirteen.Element) &&
      spreadPolynomial 2 (2 : Thirteen.Element) = 5 &&
      spreadPolynomial 2 (5 : Thirteen.Element) = 11 &&
      spreadPolynomial 2 (11 : Thirteen.Element) = 2 do
    throw (IO.userError "𝔽₁₃ heptagon period-3 cycle check failed")
  unless spreadTwo_f19_period3.point = (3 : Nineteen.Element) &&
      spreadPolynomial 2 (3 : Nineteen.Element) = 14 &&
      spreadPolynomial 2 (14 : Nineteen.Element) = 13 &&
      spreadPolynomial 2 (13 : Nineteen.Element) = 3 do
    throw (IO.userError "𝔽₁₉ period-3 cycle check failed")
  unless spreadTwo_f19_period2.point = (9 : Nineteen.Element) &&
      iterateMap (spreadPolynomial 2) 2 (9 : Nineteen.Element) = 9 &&
      iterateMap (spreadPolynomial 2) 1 (9 : Nineteen.Element) ≠ 9 do
    throw (IO.userError "𝔽₁₉ pentagon period-2 cycle check failed")
  for n in [1, 2, 3, 4] do
    if hn : 0 < n then
      let orb := spread2Poly_period n hn
      unless orb.bracket.lower ≤ orb.bracket.upper do
        throw (IO.userError s!"spread2Poly period {n}: invalid bracket")
  let fam := spread2Poly_separatedFamily 3
  unless fam.points.length = fib 5 do
    throw (IO.userError "spread2Poly separated family k=3 length mismatch")
  let fam4 := spread4Poly_separatedFamily 1
  unless fam4.points.length = 4 do
    throw (IO.userError "spread4Poly horseshoe k=1 expected 4 = 2^2 separated points")
  let pts4 := fam4.points.toArray
  let gap4 : Rational := 1 / 8
  for i in List.range pts4.size do
    for j in List.range pts4.size do
      if i < j then
        if hi : i < pts4.size then
          if hj : j < pts4.size then
            let mut sep := false
            for t in List.range 2 do
              let d := absDiff ((iterPoly spread4Poly t).eval (pts4[i]'hi))
                ((iterPoly spread4Poly t).eval (pts4[j]'hj))
              if gap4 ≤ d then
                sep := true
            unless sep do
              throw (IO.userError s!"spread4Poly horseshoe k=1: pair ({i},{j}) not separated")

end TestPurelib.Dynamics.Rational.Spread
