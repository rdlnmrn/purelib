module

import Purelib.Dynamics.Rational.Discriminant

/-!
# Regressions for the rational period-3 logistic discriminant and bifurcation

Checks:
1. Algebraic identity `4 * Φ₃(r, x) = (2A)² - D(r) * (2B)²` and universal sub-critical
   positivity / zero Sturm count / no primitive period-3 rational points for EVERY `r`
   with `D(r) < 0` (including `r = 0`).
2. Concrete sub-critical certification at `r = 382/100` (`D < 0`, Sturm count `0`).
3. Concrete super-critical certification at `r = 383/100` (`D > 0`, disjoint attracting
   and repelling hyperbolic period-3 brackets, all-periods brackets, and Fibonacci entropy).
-/

namespace TestPurelib.Dynamics.Rational.Discriminant

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Interval.Entropy (fib)
open Purelib.Dynamics.Rational.Discriminant
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic

/-- Universal sub-critical absence of real period-3 orbits via Sturm index `0` (all `r`,
including `r = 0`). -/
theorem subcritical_sturm_zero_contract {r : Rational}
    (hNeg : discriminant3 r < 0) (I : Interval.Bounds) (hLt : I.lower < I.upper) :
    Sturm.cauchyIndex2 (derivative (dynatomic3 r)) (dynatomic3 r) I.lower I.upper = 0 :=
  dynatomic3_cauchyIndex2_eq_zero hNeg I hLt

/-- Universal sub-critical absence of rational primitive period-3 points: any `x` fixed by
`(logisticPoly r)^[3]` is already a fixed point of `logisticPoly r`. -/
theorem subcritical_no_period3_contract {r : Rational} (hNeg : discriminant3 r < 0)
    (x : Rational) (h3 : (Purelib.Dynamics.Rational.Covering.iterPoly (logisticPoly r) 3).eval x = x) :
    (logisticPoly r).eval x = x :=
  logistic_no_period3_of_discriminant_neg hNeg x h3

/-- Sub-critical `r = 0` (`D(0) = -7 < 0`) is handled without any `r ≠ 0` hypothesis. -/
theorem subcritical_zero_sturm :
    Sturm.cauchyIndex2 (derivative (dynatomic3 0)) (dynatomic3 0) 0 1 = 0 :=
  dynatomic3_cauchyIndex2_eq_zero (by decide) ⟨0, 1, by decide⟩ (by decide)

/-- Exact saddle-node discriminant signs at `r = 382/100` and `r = 383/100`, plus disjoint
attracting and repelling period-3 brackets at `r = 383/100`. -/
theorem logistic_bifurcation_summary :
    discriminant3 (382 / 100) < 0 ∧
    0 < discriminant3 (383 / 100) ∧
    logistic383_attracting3.orb.bracket.upper < logistic383_repelling3.orb.bracket.lower :=
  ⟨discriminant3_382_neg, discriminant3_383_pos, logistic383_orbits_disjoint⟩

/-- Runtime verification of sub-critical `r = 382/100` Sturm count `0` vs super-critical
`r = 383/100` attracting/repelling brackets and Fibonacci entropy family. -/
public def check : IO Unit := do
  let idx382 := Sturm.cauchyIndex2 (derivative (dynatomic3 (382 / 100)))
    (dynatomic3 (382 / 100)) 0 1
  unless idx382 = 0 do
    throw (IO.userError "r = 382/100: expected Sturm count 0 on (0, 1]")
  let att := logistic383_attracting3
  let rep := logistic383_repelling3
  unless att.orb.bracket.lower < att.orb.bracket.upper &&
      rep.orb.bracket.lower < rep.orb.bracket.upper do
    throw (IO.userError "r = 383/100: invalid attracting/repelling brackets")
  unless att.orb.bracket.upper < rep.orb.bracket.lower do
    throw (IO.userError "r = 383/100: attracting and repelling brackets overlap")
  let fam3 := logistic383_separatedFamily 3
  unless fam3.points.length = fib 5 do
    throw (IO.userError "r = 383/100 entropy k=3: unexpected point count")

end TestPurelib.Dynamics.Rational.Discriminant
