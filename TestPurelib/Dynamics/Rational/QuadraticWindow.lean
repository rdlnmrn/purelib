module

import Purelib.Algebra.Galois.ExplicitAlgebra
import Purelib.Dynamics.Rational.QuadraticWindow

/-!
# Regressions for the purely algebraic `r = 1 + 2√2` period-3 saddle-node window

Verifies the exact divisibility identity, exact period-3 saddle-node orbit and `+1`
tangent-bifurcation multiplier, and exact minimal period-`n` algebraic orbits (`n ≥ 1`)
without any `CoherentNamed`, `BallValue`, or `Approximation.*` dependency.
-/

namespace TestPurelib.Dynamics.Rational.QuadraticWindow

open Purelib.Algebra.Galois (AlgElem)
open Purelib.Dynamics.Rational.QuadraticWindow

/-- Exact algebraic divisibility `windowCubicScaled(f_r(x)) = windowQuotientEval(x) · windowCubicScaled(x)`
holds in `ℚ(√2)`. -/
private theorem test_divisibility_in_Q2 (x : AlgElem fieldQSqrt2.toFinAlgebra) :
    windowCubicScaled sqrt2Q2 (logisticMap (1 + 2 * sqrt2Q2) x) =
      windowQuotientEval sqrt2Q2 x * windowCubicScaled sqrt2Q2 x :=
  windowCubicScaled_logisticMap sqrt2Q2_sq x

/-- Exact period-3 saddle-node orbit and `+1` tangent-bifurcation multiplier in `windowPeriodThree`. -/
private theorem test_period_three_saddle_node :
    let w := windowPeriodThree
    logisticMap w.r w.x0 = w.x1 ∧
    logisticMap w.r w.x1 = w.x2 ∧
    logisticMap w.r w.x2 = w.x0 ∧
    w.ord.Pos (w.x1 - w.x0) ∧
    w.ord.Pos (w.x2 - w.x1) ∧
    logisticDeriv w.r w.x0 * logisticDeriv w.r w.x1 * logisticDeriv w.r w.x2 = 1 :=
  ⟨windowPeriodThree.laws.map01, windowPeriodThree.laws.map12, windowPeriodThree.laws.map20,
   windowPeriodThree.bounds.lt01, windowPeriodThree.bounds.lt12,
   windowPeriodThree.laws.multiplier_eq_one⟩

/-- Exact minimal period-`n` algebraic orbit constructor works for `n = 1, 2, 3, 4, 5` and all `n > 0`. -/
private def test_periodic_orbit_any (n : Nat) (hn : 0 < n) : WindowPeriodicOrbit n :=
  windowPeriodicOrbit n hn

private def test_period_1 : WindowPeriodicOrbit 1 := windowPeriodicOrbit 1 (by decide)
private def test_period_2 : WindowPeriodicOrbit 2 := windowPeriodicOrbit 2 (by decide)
private def test_period_3 : WindowPeriodicOrbit 3 := windowPeriodicOrbit 3 (by decide)
private def test_period_4 : WindowPeriodicOrbit 4 := windowPeriodicOrbit 4 (by decide)
private def test_period_5 : WindowPeriodicOrbit 5 := windowPeriodicOrbit 5 (by decide)

end TestPurelib.Dynamics.Rational.QuadraticWindow
