module

public import Purelib.Algebra.Quadratic.Pair.Norm
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Positive rational quadratic-pair norms

A positive original parameter makes every nonzero pair norm strictly
positive. Multiplicativity then proves nonvanishing of every product of
nonzero pairs, without a square-root or nonsquare inspection procedure.
-/

public section

namespace Purelib.Algebra.Quadratic.Pair

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {parameter : Rational}

/-- A nonnegative original parameter makes every pair norm nonnegative. -/
theorem norm_nonneg (nonnegative : 0 ≤ parameter) (value : Pair Rational parameter) :
    0 ≤ value.norm := by
  have first : (0 : Rational) ≤ value.re * value.re := by
    simpa only [pow_two] using Arithmetic.sq_nonneg_direct value.re
  have second : (0 : Rational) ≤ value.im * value.im := by
    simpa only [pow_two] using Arithmetic.sq_nonneg_direct value.im
  have total := Arithmetic.add_le_add_direct first (Arithmetic.mul_nonneg_direct nonnegative second)
  rewrite [zero_add] at total
  change (0 : Rational) ≤ value.re * value.re + parameter * value.im * value.im
  exact total.trans_eq (by ring1)

/-- A nonnegative original parameter bounds its original norm by a fixed scale of the same coordinate square sum.

The scale is the original parameter plus one. Both quantities use the same
retained coordinates; the nonnegative difference is parameter times the real
coordinate square plus the imaginary coordinate square.
-/
theorem norm_le_scaled_square_sum (nonnegative : 0 ≤ parameter) (value : Pair Rational parameter) :
    value.norm ≤ (parameter + 1) * (value.re ^ 2 + value.im ^ 2) := by
  have total := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct value.re))
    (Arithmetic.sq_nonneg_direct value.im)
  have lower : 0 ≤ parameter * value.re ^ 2 + value.im ^ 2 := by
    change 0 + 0 ≤ parameter * value.re ^ 2 + value.im ^ 2 at total
    have zero : (0 : Rational) + 0 = 0 := by ring1
    rewrite [zero] at total
    exact total
  apply Arithmetic.le_of_sub_nonneg_direct
  have difference : (parameter + 1) * (value.re ^ 2 + value.im ^ 2) - value.norm =
      parameter * value.re ^ 2 + value.im ^ 2 := by
    dsimp only [norm]
    ring1
  rewrite [difference]
  exact lower

/-- Every unit affine pair interpolation has norm at most the sum of its original endpoint norms.

Nonnegativity of the original parameter makes the exact displacement
correction nonnegative. The remaining endpoint weights are bounded by
one through the supplied actual unit-interval evidence.
-/
theorem norm_affine_le_endpoints (nonnegative : 0 ≤ parameter) (first last : Pair Rational parameter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (scale (1 - time) first + scale time last).norm ≤ first.norm + last.norm := by
  have remaining := Arithmetic.sub_nonneg_direct upper
  have correction := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct lower remaining) (norm_nonneg nonnegative (last + -first))
  have convex : (scale (1 - time) first + scale time last).norm ≤
      (1 - time) * first.norm + time * last.norm := by
    apply Arithmetic.le_of_sub_nonneg_direct
    rewrite [norm_affine]
    exact correction.trans_eq (by ring1)
  have budget := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct lower (norm_nonneg nonnegative first))
    (Arithmetic.mul_nonneg_direct remaining (norm_nonneg nonnegative last))
  apply convex.trans
  apply Arithmetic.le_of_sub_nonneg_direct
  exact (show (0 : Rational) = 0 + 0 by ring1).trans_le (budget.trans_eq (by ring1))

/-- A positive original parameter makes every nonzero pair norm strictly positive. -/
theorem norm_pos (positive : 0 < parameter) (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    0 < value.norm := by
  have coordinate : value.norm = value.re ^ 2 + parameter * value.im ^ 2 := by
    unfold norm
    ring1
  rewrite [coordinate]
  by_cases imaginaryZero : value.im = 0
  · have realNonzero : value.re ≠ 0 := by
      intro realZero
      exact nonzero (Pair.ext realZero imaginaryZero)
    rewrite [imaginaryZero, zero_pow (by decide), mul_zero, add_zero]
    exact Arithmetic.exact_rational_sq_pos realNonzero
  · exact Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct value.re)
      (Arithmetic.mul_pos_direct positive (Arithmetic.exact_rational_sq_pos imaginaryZero))

/-- Nonzero rational pairs with one positive parameter have nonzero product. -/
theorem mul_ne_zero_of_pos_parameter (positive : 0 < parameter) (left right : Pair Rational parameter)
    (leftNonzero : left ≠ 0) (rightNonzero : right ≠ 0) : left * right ≠ 0 := by
  intro zero
  have productPositive := Arithmetic.mul_pos_direct (norm_pos positive left leftNonzero)
    (norm_pos positive right rightNonzero)
  rewrite [← norm_mul, zero] at productPositive
  change (0 : Rational) < 0 * 0 + parameter * 0 * 0 at productPositive
  rewrite [mul_zero, mul_zero, add_zero] at productPositive
  exact productPositive.false

end Purelib.Algebra.Quadratic.Pair

public section

namespace Purelib.Algebra.Quadratic.Pair

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The smaller of one and the original parameter scales the coordinate square sum below the same pair norm.

Each coordinate square is nonnegative. The retained rational minimum
bounds its corresponding coefficient separately, so the claim applies
to every original rational parameter without a positivity assumption.
-/
theorem scaled_square_sum_le_norm {parameter : Rational} (value : Pair Rational parameter) :
    min 1 parameter * (value.re ^ 2 + value.im ^ 2) ≤ value.norm := by
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Basic.min_le_left (1 : Rational) parameter) (Arithmetic.sq_nonneg_direct value.re)
  have last := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Basic.min_le_right (1 : Rational) parameter) (Arithmetic.sq_nonneg_direct value.im)
  exact (show min 1 parameter * (value.re ^ 2 + value.im ^ 2) =
      min 1 parameter * value.re ^ 2 + min 1 parameter * value.im ^ 2 by ring1).trans_le
    ((Arithmetic.add_le_add_direct first last).trans_eq (by dsimp only [norm]; ring1))

/-- Two nonnegative weighted norm bounds control the sum in the same positive quadratic parameter.

The common rational density remains arbitrary. Zero weights force the
corresponding original pair to vanish; positive weights use the exact norm
of their weighted coordinate difference. No square root or replacement
norm/product operation is introduced.
-/
theorem norm_add_weighted {parameter : Rational} (positive : 0 < parameter)
    {first last : Pair Rational parameter} {density leftWeight rightWeight : Rational}
    (leftNonnegative : 0 ≤ leftWeight) (rightNonnegative : 0 ≤ rightWeight)
    (firstBound : first.norm ≤ density * leftWeight ^ 2)
    (lastBound : last.norm ≤ density * rightWeight ^ 2) :
    (first + last).norm ≤ density * (leftWeight + rightWeight) ^ 2 := by
  by_cases leftZero : leftWeight = 0
  · subst leftWeight
    have firstZeroBound : first.norm ≤ 0 := firstBound.trans_eq (by ring1)
    have firstZero : first = 0 := by
      by_cases zero : first = 0
      · exact zero
      · exact False.elim ((norm_pos positive first zero).2 firstZeroBound)
    rewrite [firstZero, _root_.zero_add, _root_.zero_add]
    exact lastBound
  by_cases rightZero : rightWeight = 0
  · subst rightWeight
    have lastZeroBound : last.norm ≤ 0 := lastBound.trans_eq (by ring1)
    have lastZero : last = 0 := by
      by_cases zero : last = 0
      · exact zero
      · exact False.elim ((norm_pos positive last zero).2 lastZeroBound)
    rewrite [lastZero, _root_.add_zero, _root_.add_zero]
    exact firstBound
  have leftPositive : 0 < leftWeight := lt_of_le_of_ne leftNonnegative (Ne.symm leftZero)
  have rightPositive : 0 < rightWeight := lt_of_le_of_ne rightNonnegative (Ne.symm rightZero)
  have square := norm_nonneg positive.le
    (⟨rightWeight * first.re - leftWeight * last.re,
      rightWeight * first.im - leftWeight * last.im⟩ : Pair Rational parameter)
  have identity : (⟨rightWeight * first.re - leftWeight * last.re,
      rightWeight * first.im - leftWeight * last.im⟩ : Pair Rational parameter).norm =
      (leftWeight + rightWeight) * (rightWeight * first.norm + leftWeight * last.norm) -
        (first + last).norm * (leftWeight * rightWeight) := by
    dsimp only [norm]
    simp only [Pair.add_re, Pair.add_im]
    ring1
  rewrite [identity] at square
  have estimate : (first + last).norm * (leftWeight * rightWeight) ≤
      (leftWeight + rightWeight) * (rightWeight * first.norm + leftWeight * last.norm) :=
    Arithmetic.le_of_sub_nonneg_direct square
  have sumNonnegative : 0 ≤ leftWeight + rightWeight :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct leftNonnegative rightNonnegative)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound rightNonnegative)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound leftNonnegative)) sumNonnegative
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := leftWeight * rightWeight) _
    (Arithmetic.mul_pos_direct leftPositive rightPositive)
  exact (estimate.trans scaled).trans_eq (by ring1)

end Purelib.Algebra.Quadratic.Pair

namespace Purelib.Algebra.Quadratic.Pair

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Two positive radial readings retain their squared-difference payment even at zero input weight. -/
private theorem radial_difference_le (weight first last baseline : Rational)
    (weightNonnegative : 0 ≤ weight) (firstNonnegative : 0 ≤ first) (lastNonnegative : 0 ≤ last)
    (firstLower : baseline ≤ weight * first ^ 2) (lastLower : baseline ≤ weight * last ^ 2) :
    weight * (first - last) ^ 2 ≤ (weight * first ^ 2 - baseline) + (weight * last ^ 2 - baseline) := by
  have productLower : baseline ≤ weight * (first * last) := by
    rcases Basic.le_total first last with before | after
    · exact firstLower.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((show first ^ 2 = first * first by ring1).trans_le
          (Arithmetic.mul_le_mul_of_nonneg_left_direct before firstNonnegative)) weightNonnegative)
    · exact lastLower.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((show last ^ 2 = last * last by ring1).trans_le
          ((Arithmetic.mul_le_mul_of_nonneg_right_direct after lastNonnegative).trans_eq (by ring1)))
        weightNonnegative)
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.sub_nonneg_direct productLower)
  exact Arithmetic.le_of_sub_nonneg_direct (nonnegative.trans_eq (by ring1))

/-- The original coordinate square bound controls the sum of two genuine quadratic vectors. -/
private theorem norm_add_two {parameter : Rational} (nonnegative : 0 ≤ parameter)
    (first last : Pair Rational parameter) :
    (first + last).norm ≤ 2 * (first.norm + last.norm) := by
  have original := norm_nonneg nonnegative (first - last)
  have identity : (first - last).norm = 2 * (first.norm + last.norm) - (first + last).norm := by
    dsimp only [norm]
    simp only [Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im]
    ring1
  exact Arithmetic.le_of_sub_nonneg_direct (original.trans_eq identity)

/-- Actual radial payments and a genuine unit direction bound the same weighted quadratic-vector discrepancy.

The nonnegative weight may be zero. Both scalar excesses are measured from
one retained baseline, while the actual direction comparison remains a
separate operand. No division by the weight or completed square root is
used to combine these independent payments.
-/
public theorem weighted_norm_scaled_sub_le {parameter : Rational} (nonnegative : 0 ≤ parameter)
    (weight : Rational) (weightNonnegative : 0 ≤ weight)
    (first last : Pair Rational parameter) (firstUnit : first.norm = 1)
    (firstRadius lastRadius baseline firstBudget lastBudget directionBudget : Rational)
    (firstNonnegative : 0 ≤ firstRadius) (lastNonnegative : 0 ≤ lastRadius)
    (firstPaid : 0 ≤ weight * firstRadius ^ 2 - baseline ∧
      weight * firstRadius ^ 2 - baseline ≤ firstBudget)
    (lastPaid : 0 ≤ weight * lastRadius ^ 2 - baseline ∧
      weight * lastRadius ^ 2 - baseline ≤ lastBudget)
    (directions : (first - last).norm ≤ directionBudget) :
    weight * (scale firstRadius first - scale lastRadius last).norm ≤
      2 * (firstBudget + lastBudget) + 2 * (baseline + lastBudget) * directionBudget := by
  have split : scale firstRadius first - scale lastRadius last =
      scale (firstRadius - lastRadius) first + scale lastRadius (first - last) := by
    apply Pair.ext <;> dsimp only [scale] <;>
      simp only [Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im] <;> ring1
  have original := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (norm_add_two nonnegative (scale (firstRadius - lastRadius) first)
      (scale lastRadius (first - last))) weightNonnegative
  rewrite [norm_scale, norm_scale, firstUnit] at original
  have scalar := (radial_difference_le weight firstRadius lastRadius baseline weightNonnegative
    firstNonnegative lastNonnegative (Arithmetic.le_of_sub_nonneg_direct firstPaid.1)
    (Arithmetic.le_of_sub_nonneg_direct lastPaid.1)).trans
      (Arithmetic.add_le_add_direct firstPaid.2 lastPaid.2)
  have lastUpper := ((Arithmetic.sub_le_iff_le_add_direct).mp lastPaid.2).trans_eq
    (show lastBudget + baseline = baseline + lastBudget by ring1)
  have product := Arithmetic.mul_le_mul_direct lastUpper directions (norm_nonneg nonnegative _)
    ((Arithmetic.mul_nonneg_direct weightNonnegative (Arithmetic.sq_nonneg_direct lastRadius)).trans lastUpper)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct scalar product)
    (by decide : (0 : Rational) ≤ 2)
  rewrite [split]
  calc
    _ ≤ 2 * (weight * (firstRadius - lastRadius) ^ 2 +
        (weight * lastRadius ^ 2) * (first - last).norm) := original.trans_eq (by ring1)
    _ ≤ 2 * (firstBudget + lastBudget + (baseline + lastBudget) * directionBudget) := paid
    _ = _ := by ring1

end Purelib.Algebra.Quadratic.Pair
