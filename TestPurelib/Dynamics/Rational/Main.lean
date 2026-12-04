module

import TestPurelib.Dynamics.Rational.Bracket
import TestPurelib.Dynamics.Rational.Sharkovsky
import TestPurelib.Dynamics.Rational.Entropy
import TestPurelib.Dynamics.Rational.Chaos
import TestPurelib.Dynamics.Rational.Stability
import TestPurelib.Dynamics.Rational.Discriminant
import TestPurelib.Dynamics.Rational.PiecewiseAffine
import TestPurelib.Dynamics.Rational.Spread

/-!
# Standalone Gaussian-free runtime regression for `Purelib.Dynamics.Rational`

Exercises all five rational-dynamics runtime checks:
1. `P(x) = x² - 29/16` (exact 3-cycle → rational brackets of periods 1–6 and Sharkovsky),
2. `f_r(x) = r x (1 - x)` at `r = 382/100` (Sturm count 0) vs `r = 383/100` (attracting
   and repelling rational 3-cycle brackets),
3. literal-`ℚ` Fibonacci entropy (`F_{k+2}`) and finite-horizon Li–Yorke pairs,
4. exact-`ℚ` piecewise-affine orbits of periods 1–7,
5. finite-field `𝔽₁₁`, `𝔽₁₃` (heptagon), and `𝔽₁₉` cycles of `S₂(s) = 4s(1 - s)`.
-/

open TestPurelib.Dynamics.Rational

/-- Execute the complete purely rational dynamics runtime regression suite. -/
public def main : IO Unit := do
  Bracket.check
  Sharkovsky.check
  Entropy.check
  Chaos.check
  Stability.check
  Discriminant.check
  PiecewiseAffine.check
  Spread.check
