module

public import Purelib.Calculus.Linear.Euler

/-! # Forward execution of the original Euler trace -/

public section

namespace Purelib.Calculus.Linear.Euler

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra (Matrix)

/-- Advance the current vector from its original finite step index. -/
private def advance {size : Nat} (coefficients : Nat → Matrix Canonical size) (widths : Nat → Rational) :
    Nat → Nat → Vec Canonical size → Vec Canonical size
  | 0, _, current => current
  | remaining + 1, index, current =>
      advance coefficients widths remaining (index + 1) (step (coefficients index) (widths index) current)

/-- Execute the original ordered Euler schedule with a current vector and step index.

The recursion advances the vector before it recurs, so the executable
keeps the current vector instead of a stack of pending steps.
-/
def traceForward {size : Nat} (coefficients : Nat → Matrix Canonical size) (widths : Nat → Rational)
    (initial : Vec Canonical size) (count : Nat) : Vec Canonical size :=
  advance coefficients widths count 0 initial

/-- Advancing an attained original trace prefix reads the exact longer prefix. -/
private theorem advance_trace_eq {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) (initial : Vec Canonical size) (remaining index : Nat) :
    advance coefficients widths remaining index (trace coefficients widths initial index) =
      trace coefficients widths initial (index + remaining) := by
  induction remaining generalizing index with
  | zero => rfl
  | succ remaining prior =>
      change advance coefficients widths remaining (index + 1) (trace coefficients widths initial (index + 1)) = _
      exact (prior (index + 1)).trans (congrArg (trace coefficients widths initial) (Nat.succ_add index remaining))

/-- The forward execution reads the same original trace at every count and input. -/
theorem traceForward_eq {size : Nat} (coefficients : Nat → Matrix Canonical size) (widths : Nat → Rational)
    (initial : Vec Canonical size) (count : Nat) :
    traceForward coefficients widths initial count = trace coefficients widths initial count :=
  (advance_trace_eq coefficients widths initial count 0).trans
    (congrArg (trace coefficients widths initial) (Nat.zero_add count))

end Purelib.Calculus.Linear.Euler

end
