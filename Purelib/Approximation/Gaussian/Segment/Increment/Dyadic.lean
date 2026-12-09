module

public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Rational.Geometric.DyadicCount
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Tactic.Ring

/-! # Increment bounds on a retained dyadic endpoint word -/

namespace Purelib.Approximation.Gaussian.Segment.Increment

open Purelib.Algebra
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.DyadicCount (dyadic_count_cancel)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Indexed (normSq_sumFin_le)
open Purelib.Data.Rat.Fraction (Rational)

/-- Bound the increment between the first and last readings of a dyadic endpoint word.

Each adjacent pair uses the same squared step allowance derived from
`widthSquare`. The quadratic allowance survives unchanged, the fourth-order
allowance loses one quarter power per depth, and the absolute residual pays
the squared number of steps.
-/
public theorem bound_of_dyadic_steps (depth : Nat) (values : Fin (2 ^ depth + 1) → Canonical)
    (widthSquare quadratic quartic residual : Rational)
    (localBound : ∀ step : Fin (2 ^ depth),
      normSq (values step.succ - values step.castSucc) ≤
        quadratic * quarterRadius widthSquare depth + quartic * (quarterRadius widthSquare depth) ^ 2 + residual) :
    normSq (values (Fin.last (2 ^ depth)) - values 0) ≤
      quadratic * widthSquare + quartic * (widthSquare * quarterRadius widthSquare depth) +
        ((2 ^ depth : Nat) : Rational) ^ 2 * residual := by
  let square := quarterRadius widthSquare depth
  let count := ((2 ^ depth : Nat) : Rational)
  have countSquare : count ^ 2 * square = widthSquare :=
    (show count ^ 2 * square = count * (count * square) by ring1).trans
      (dyadic_count_cancel widthSquare depth)
  have estimate := normSq_sumFin_le
    (fun step : Fin (2 ^ depth) => values step.succ - values step.castSucc)
    (quadratic * square + quartic * square ^ 2 + residual) localBound
  calc
    _ = normSq (FiniteSum.Fin.sumFin
          (fun step : Fin (2 ^ depth) => values step.succ - values step.castSucc)) :=
        congrArg normSq (FiniteSum.Fin.sumFin_successive_differences values).symm
    _ ≤ count ^ 2 * (quadratic * square + quartic * square ^ 2 + residual) := estimate
    _ = quadratic * (count ^ 2 * square) + quartic * ((count ^ 2 * square) * square) +
        count ^ 2 * residual := by ring1
    _ = _ := by rw [countSquare]

end Purelib.Approximation.Gaussian.Segment.Increment
