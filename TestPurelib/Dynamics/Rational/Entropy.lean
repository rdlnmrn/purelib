module

import Purelib.Dynamics.Rational.Entropy

/-!
# Regressions for literal-rational Fibonacci topological entropy

Checks:
1. Quantified `fibonacciSeparatedFamily` cardinality `fib (k + 2)` and exponential
   growth `3 ^ k ≤ 2 ^ k * length`.
2. Concrete `quad29Over16_separatedFamily` literal rational point separation at runtime.
-/

namespace TestPurelib.Dynamics.Rational.Entropy

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Interval.Entropy (fib)
open Purelib.Dynamics.Rational.BracketCycle (absDiff)
open Purelib.Dynamics.Rational.Covering (iterPoly)
open Purelib.Dynamics.Rational.Entropy
  (RatFibonacciCover RatHorseshoeCover fibonacciSeparatedFamily fibonacciSeparatedFamily_length
   fibonacciSeparatedFamily_exp_bound horseshoeSeparatedFamily horseshoeSeparatedFamily_length
   quad29Over16_fibCover quad29Over16_separatedFamily quad29Over16_separatedFamily_length)
open Purelib.Dynamics.Rational.PeriodThree (quad29Over16)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Quantified entropy contract: exact Fibonacci cardinality and `(3/2)^k` growth. -/
theorem fibonacci_entropy_contract {P : CoordinatePolynomial} (fc : RatFibonacciCover P)
    (k : Nat) :
    (fibonacciSeparatedFamily fc k).points.length = fib (k + 2) ∧
      3 ^ k ≤ 2 ^ k * (fibonacciSeparatedFamily fc k).points.length :=
  ⟨fibonacciSeparatedFamily_length fc k, fibonacciSeparatedFamily_exp_bound fc k⟩

/-- Quantified 2-branch horseshoe entropy contract: exact `2 ^ (k + 1)` cardinality
(`h_top ≥ log 2`). -/
theorem horseshoe_entropy_contract {P : CoordinatePolynomial} (hc : RatHorseshoeCover P)
    (k : Nat) :
    (horseshoeSeparatedFamily hc k).points.length = 2 ^ (k + 1) :=
  horseshoeSeparatedFamily_length hc k

/-- Concrete cardinality check for `quad29Over16` at horizon `k = 4` (`fib 6 = 8`). -/
theorem quad29Over16_separatedFamily_4_length :
    (quad29Over16_separatedFamily 4).points.length = 8 := by
  rw [quad29Over16_separatedFamily_length 4]
  decide

/-- Runtime verification of literal-`ℚ` separated points on `quad29Over16` for `k = 1..4`. -/
public def check : IO Unit := do
  let gap := quad29Over16_fibCover.gap
  for k in [1, 2, 3, 4] do
    let fam := quad29Over16_separatedFamily k
    unless fam.points.length = fib (k + 2) do
      throw (IO.userError s!"quad29Over16 entropy k={k}: unexpected point count")
    let pts := fam.points.toArray
    for i in List.range pts.size do
      for j in List.range pts.size do
        if i < j then
          if hi : i < pts.size then
            if hj : j < pts.size then
              let mut sep := false
              for t in List.range (k + 1) do
                let d := absDiff ((iterPoly quad29Over16 t).eval (pts[i]'hi))
                  ((iterPoly quad29Over16 t).eval (pts[j]'hj))
                if gap ≤ d then
                  sep := true
              unless sep do
                throw (IO.userError s!"quad29Over16 entropy k={k}: pair ({i},{j}) not separated")

end TestPurelib.Dynamics.Rational.Entropy
