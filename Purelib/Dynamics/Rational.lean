module

public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Dynamics.Rational.PeriodThree
public import Purelib.Dynamics.Rational.BracketCycle
public import Purelib.Dynamics.Rational.WalkClose
public import Purelib.Dynamics.Rational.Sharkovsky
public import Purelib.Dynamics.Rational.RationalMap
public import Purelib.Dynamics.Rational.Entropy
public import Purelib.Dynamics.Rational.Chaos
public import Purelib.Dynamics.Rational.Stability
public import Purelib.Dynamics.Rational.Discriminant
public import Purelib.Dynamics.Rational.PiecewiseAffine
public import Purelib.Dynamics.Rational.QuadraticWindow
public import Purelib.Dynamics.Rational.Spread
public import Purelib.Dynamics.Rational.AlgebraicOrbit
public import Purelib.Dynamics.Rational.AlgebraicOrbit.Multiplier

/-!
# Purely rational one-dimensional dynamics

Public facade for the completion-free rational dynamics library, uniting:

- **Route A (rational polynomial & rational-map brackets):** `Covering`, `OrbitBracket`,
  `PeriodThree`, `BracketCycle`, `WalkClose`, `Sharkovsky`, `RationalMap`, `Entropy`,
  `Chaos`, `Stability`, and `Discriminant`.
- **Route B (piecewise-affine maps with exact `x ∈ ℚ` periodic orbits and exact algebraic
  `r = 1 + 2√2` saddle-node window orbits):** `PiecewiseAffine` and `QuadraticWindow`.
- **Route C (Wildberger spread polynomials & characteristic-free finite-field cycles):**
  `Spread`.

Every module in this tree operates over exact rational fractions, rational intervals,
dense rational polynomials, or explicit finite algebraic extensions with zero dependency
on Gaussian approximations, root-isolation completions, or Cauchy real-number constructions.
-/
