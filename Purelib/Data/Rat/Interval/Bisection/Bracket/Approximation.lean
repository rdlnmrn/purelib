module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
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
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {map : Rational → Rational} {target : Rational}

/-- Later brackets refine every earlier retained bracket in the same original refinement. -/
public theorem refine_latest_refines_between (initial : Bracket map target) {earlier later : Nat}
    (ordered : earlier ≤ later) :
    (latest (initial.refine later)).interval.Refines (latest (initial.refine earlier)).interval := by
  induction ordered with
  | refl => exact ⟨Basic.le_refl _, Basic.le_refl _⟩
  | @step depth _ previous =>
    rewrite [refine_latest_succ]
    have child := (latest (initial.refine depth)).bisect_refines
    exact ⟨previous.1.trans child.1, child.2.trans previous.2⟩

/-- The retained bracket's exact squared width is the quarter schedule at the same finite index. -/
public theorem refine_latest_width_sq (initial : Bracket map target) (depth : Nat) :
    (latest (initial.refine depth)).interval.width ^ 2 = quarterRadius (initial.interval.width ^ 2) depth := by
  rewrite [quarterRadius_eq_mul_pow]
  induction depth with
  | zero =>
    rewrite [refine_latest_zero, pow_zero, mul_one]
    rfl
  | succ depth prior =>
    rewrite [refine_latest_succ, bisect_width_sq, prior, pow_succ]
    ring1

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

/-- A squared Lipschitz bound on the original restriction pays the finite residual at the sampled clock.

The original interval's endpoint observations bracket the target. Their
difference bounds the original lower sample's signed residual, with the
retained midpoint refinement providing the exact squared width.
-/
public theorem clock_residual_sq (initial : Bracket map target) (slope : Rational)
    (modulus : ∀ first last, initial.interval.Contains first → initial.interval.Contains last →
      (map last - map first) ^ 2 ≤ slope * (last - first) ^ 2)
    (depth : Nat) :
    (target - map (latest (initial.refine depth)).interval.lower) ^ 2 ≤
      slope * quarterRadius (initial.interval.width ^ 2) depth := by
  let saved := latest (initial.refine depth)
  have nested := initial.refine_latest_refines depth
  have lower : initial.interval.Contains saved.interval.lower := ⟨nested.1, saved.interval.valid.trans nested.2⟩
  have upper : initial.interval.Contains saved.interval.upper := ⟨nested.1.trans saved.interval.valid, nested.2⟩
  have width := modulus saved.interval.lower saved.interval.upper lower upper
  change (map saved.interval.upper - map saved.interval.lower) ^ 2 ≤ slope * saved.interval.width ^ 2 at width
  rewrite [← saved.lower_eq, ← saved.upper_eq, refine_latest_width_sq] at width
  change (target - map saved.interval.lower) ^ 2 ≤ _
  rewrite [← saved.lower_eq]
  exact (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct saved.below)
    (Arithmetic.sub_le_sub_right_direct saved.above saved.lowerValue) 2).trans width

/-- A small residual places the original clock near the same retained bracket.

The quantitative secant margin concerns the original restriction.
A rational clock whose value differs from the target by at most the
given residual belongs to every retained interval enlarged at both
ends by the residual divided by that margin.
-/
public theorem contains_of_residual (initial : Bracket map target) (floor : Rational) (floorPositive : 0 < floor)
    (secant : ∀ first last, initial.interval.Contains first → initial.interval.Contains last →
      first < last → (last - first) * floor ≤ map last - map first)
    (time : Rational) (inside : initial.interval.Contains time)
    (residual : Rational) (residualNonnegative : 0 ≤ residual)
    (error : target - residual ≤ map time ∧ map time ≤ target + residual) (depth : Nat) :
    let saved := (latest (initial.refine depth)).interval
    saved.lower - residual / floor ≤ time ∧ time ≤ saved.upper + residual / floor := by
  let saved := latest (initial.refine depth)
  change saved.interval.lower - residual / floor ≤ time ∧ time ≤ saved.interval.upper + residual / floor
  have nested := initial.refine_latest_refines depth
  have lower : initial.interval.Contains saved.interval.lower := ⟨nested.1, saved.interval.valid.trans nested.2⟩
  have upper : initial.interval.Contains saved.interval.upper := ⟨nested.1.trans saved.interval.valid, nested.2⟩
  have padding := Field.div_nonneg_direct residualNonnegative floorPositive.le
  constructor
  · by_cases after : saved.interval.lower ≤ time
    · calc
        _ ≤ saved.interval.lower - 0 := Arithmetic.sub_le_sub_left_direct padding _
        _ = saved.interval.lower := by ring1
        _ ≤ _ := after
    · have ordered := secant time saved.interval.lower inside lower (Arithmetic.lt_of_not_ge_direct after)
      have paid : (saved.interval.lower - time) * floor ≤ residual := by
        calc
          _ ≤ map saved.interval.lower - map time := ordered
          _ ≤ target - (target - residual) := Arithmetic.sub_le_sub_direct
            (saved.lower_eq ▸ saved.below) error.1
          _ = _ := by ring1
      have distance := (Field.le_div_iff_pos floorPositive).mpr paid
      calc
        _ = (saved.interval.lower - time) + (time - residual / floor) := by ring1
        _ ≤ residual / floor + (time - residual / floor) := Arithmetic.add_le_add_right_direct distance _
        _ = _ := by ring1
  · by_cases before : time ≤ saved.interval.upper
    · calc
        _ ≤ saved.interval.upper := before
        _ = saved.interval.upper + 0 := by ring1
        _ ≤ _ := Arithmetic.add_le_add_direct (Basic.le_refl _) padding
    · have ordered := secant saved.interval.upper time upper inside (Arithmetic.lt_of_not_ge_direct before)
      have paid : (time - saved.interval.upper) * floor ≤ residual := by
        calc
          _ ≤ map time - map saved.interval.upper := ordered
          _ ≤ target + residual - target := Arithmetic.sub_le_sub_direct error.2
            (saved.upper_eq ▸ saved.above)
          _ = _ := by ring1
      have distance := (Field.le_div_iff_pos floorPositive).mpr paid
      calc
        _ = (time - saved.interval.upper) + saved.interval.upper := by ring1
        _ ≤ residual / floor + saved.interval.upper := Arithmetic.add_le_add_right_direct distance _
        _ = _ := by ring1

end Purelib.Data.Rat.Interval.Bisection.Bracket
