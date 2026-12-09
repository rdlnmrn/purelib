module

import Purelib.Polynomial.Dense.Rational.Pair.Primitive

/-! Runtime regressions for exact rational primitive decisions. -/

open Purelib.Polynomial.Dense.Rational.Pair (decidePrimitive quotientDerivativeNumerator)

/-- Check repeated factors, polynomial cancellation, multi-step peels, and squarefree obstructions. -/
public def main : IO Unit := do
  -- (2x+1)/(x²(x+1)²) differentiates from -1/(x(x+1)).
  match decidePrimitive ⟨[2, 1]⟩ ⟨[1, 2, 1, 0, 0]⟩ with
  | .decided _ _ (.integrated primitive) =>
    let denominator := primitive.bottom.eval 2
    let observed := (quotientDerivativeNumerator primitive.top primitive.bottom).eval 2
    unless denominator ≠ 0 ∧ 36 * observed = 5 * (denominator * denominator) do
      throw (IO.userError "The repeated-factor primitive did not give the expected derivative.")
  | _ => throw (IO.userError "The two repeated factors did not yield a primitive.")
  -- (x²-1)/(x-1) cancels to x+1 and integrates polynomially.
  match decidePrimitive ⟨[1, 0, -1]⟩ ⟨[1, -1]⟩ with
  | .decided _ (.squarefree _) (.integrated primitive) =>
    let denominator := primitive.bottom.eval 2
    let observed := (quotientDerivativeNumerator primitive.top primitive.bottom).eval 2
    unless denominator ≠ 0 ∧ observed = 3 * (denominator * denominator) do
      throw (IO.userError "The cancelled polynomial quotient did not give the expected derivative.")
  | _ => throw (IO.userError "The cancelled polynomial quotient did not yield a primitive.")
  -- 2/x³ takes two Hermite peels to reach -1/x².
  match decidePrimitive ⟨[2]⟩ ⟨[1, 0, 0, 0]⟩ with
  | .decided _ (.lower _ (.lower _ (.squarefree _))) (.integrated primitive) =>
    let denominator := primitive.bottom.eval 2
    let observed := (quotientDerivativeNumerator primitive.top primitive.bottom).eval 2
    unless denominator ≠ 0 ∧ 4 * observed = denominator * denominator do
      throw (IO.userError "The triple-pole primitive did not give the expected derivative.")
  | _ => throw (IO.userError "The triple-pole quotient did not perform two Hermite peels.")
  -- This squarefree denominator has no rational roots.
  match decidePrimitive ⟨[1]⟩ ⟨[1, 0, 1]⟩ with
  | .decided _ _ (.obstructed _) => pure ()
  | _ => throw (IO.userError "The irreducible squarefree denominator did not yield an obstruction.")
  -- The first reduction of (x²+x+1)/(x²(x+1)) leaves a simple-pole part.
  match decidePrimitive ⟨[1, 1, 1]⟩ ⟨[1, 1, 0, 0]⟩ with
  | .decided _ (.lower _ _) (.obstructed _) => pure ()
  | _ => throw (IO.userError "The mixed pole orders lost their terminal squarefree obstruction.")
  match decidePrimitive ⟨[1]⟩ ⟨[]⟩ with
  | .invalid _ => pure ()
  | _ => throw (IO.userError "A zero denominator was accepted.")
