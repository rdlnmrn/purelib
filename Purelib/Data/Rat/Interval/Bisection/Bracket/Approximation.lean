module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Rat.Interval.Bisection.Bracket.Residual
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# A finite-request name for a bracketed clock

The rational sample at each finite index is the original bisection
bracket's lower endpoint. The bracket's exact quarter-width-squared
contraction supplies the sample movement allowance. A bound on the
original map's variation also bounds its residual at each sample.
-/

namespace Purelib.Data.Rat.Interval.Bisection.Bracket

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {map : Rational → Rational} {target : Rational}

/-- The squared lower reading is bounded by the larger signed endpoint radius of the initial bracket. -/
private theorem lower_sq_bound (initial : Bracket map target) (depth : Nat) :
    (latest (initial.refine depth)).interval.lower ^ 2 ≤
      max (-initial.interval.lower) initial.interval.upper ^ 2 := by
  let saved := (latest (initial.refine depth)).interval
  let radius := max (-initial.interval.lower) initial.interval.upper
  have within := initial.refine_latest_refines depth
  by_cases nonnegative : 0 ≤ saved.lower
  · exact Arithmetic.pow_le_pow_direct nonnegative
      (saved.valid.trans (within.2.trans (Basic.le_max_right _ _))) 2
  · have signed := (Arithmetic.lt_of_not_ge_direct nonnegative).le
    have negNonnegative := Arithmetic.neg_le_neg_direct signed
    rewrite [neg_zero] at negNonnegative
    calc
      _ = (-saved.lower) ^ 2 := by ring1
      _ ≤ radius ^ 2 := Arithmetic.pow_le_pow_direct negNonnegative
        ((Arithmetic.neg_le_neg_direct within.1).trans (Basic.le_max_left _ _)) 2

/-- The original contraction brackets supply a constructive clock approximation.

The samples are the actual lower endpoints at their original depths.
No replacement partition, root formula, or rational root is required.
-/
public def clockApproximation (initial : Bracket map target) : GeometricApproximation where
  sample depth := realPoint (latest (initial.refine depth)).interval.lower
  errorScale := initial.interval.width ^ 2
  errorScale_nonneg := Arithmetic.sq_nonneg_direct _
  later_close := by
    intro earlier later ordered
    let first := (latest (initial.refine earlier)).interval
    let last := (latest (initial.refine later)).interval
    have nested := initial.refine_latest_refines_between ordered
    have nonnegative := Arithmetic.sub_nonneg_direct nested.1
    have small : last.lower - first.lower ≤ first.width := by
      have contained := last.valid.trans nested.2
      exact Arithmetic.sub_le_sub_right_direct contained first.lower
    rewrite [realPoint_sub, normSq_realPoint, ← refine_latest_width_sq]
    exact Arithmetic.pow_le_pow_direct nonnegative small 2
  centerBound := max (-initial.interval.lower) initial.interval.upper ^ 2
  centerBound_nonneg := Arithmetic.sq_nonneg_direct _
  sample_bounded depth := by
    rewrite [normSq_realPoint]
    exact initial.lower_sq_bound depth

/-- Every finite clock sample uses the same original lower bracket reading. -/
public theorem clockApproximation_sample (initial : Bracket map target) (depth : Nat) :
    initial.clockApproximation.sample depth = realPoint (latest (initial.refine depth)).interval.lower := (rfl)

end Purelib.Data.Rat.Interval.Bisection.Bracket
