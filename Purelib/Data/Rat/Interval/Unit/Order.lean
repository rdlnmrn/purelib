module

public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Tactic.Ring

/-!
# Order of invertible rational unit maps

A rational map which starts at the upper endpoint of the unit interval
and has a Lipschitz left inverse is strictly decreasing if the map is
also Lipschitz. A finite bracket around an actual image value suffices.
-/

namespace Purelib.Data.Rat.Interval.Unit

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Bisection (Bracket)

variable {f g : Rational → Rational} {slope inverseSlope : Rational}

variable (start : f 0 = 1)
  (maps : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t ∧ f t ≤ 1)
  (inverse : ∀ t, 0 ≤ t → t ≤ 1 → g (f t) = t)
  (forwardPositive : 0 < slope) (inversePositive : 0 < inverseSlope)
  (forward : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (f u - f v) ^ 2 ≤ slope * (u - v) ^ 2)
  (backward : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (g u - g v) ^ 2 ≤ inverseSlope * (u - v) ^ 2)

include start maps inverse forwardPositive inversePositive forward backward

/-- A rational unit map with a Lipschitz left inverse strictly reverses order when it starts at one.

If the later image were at least the earlier one, the image of the later
parameter would lie between the two images of the initial subinterval.
Finite rational bisection brackets that actual image, and the inverse bound
would bring an earlier parameter closer than the original parameter gap.
The two moduli bound squared differences. -/
public theorem strictAnti_of_lipschitz_leftInverse {x y : Rational}
    (xLower : 0 ≤ x) (yUpper : y ≤ 1) (order : x < y) : f y < f x := by
  apply Arithmetic.lt_of_not_ge_direct
  intro wrong
  have yLower := xLower.trans order.le
  have yImage := maps y yLower yUpper
  let interval : Bounds := ⟨0, x, xLower⟩
  let initial := Bracket.ofInterval (fun t => -f t) (-f y) interval
    (Arithmetic.neg_le_neg_direct (yImage.2.trans_eq start.symm))
    (Arithmetic.neg_le_neg_direct wrong)
  let gap := (y - x) ^ 2
  let budget := gap / 2
  let tolerance := budget / inverseSlope
  have gapPositive : 0 < gap := Arithmetic.pow_pos_direct (Arithmetic.sub_pos_direct order) 2
  have twoPositive : (0 : Rational) < 2 := by decide +kernel
  have budgetPositive := Field.div_pos_direct gapPositive twoPositive
  have tolerancePositive : 0 < tolerance := Field.div_pos_direct budgetPositive inversePositive
  let depth := initial.sufficientDepth slope tolerance
  let saved := Bracket.latest (initial.refine depth)
  have refined := initial.refine_latest_refines depth
  have lowerNonnegative : 0 ≤ saved.interval.lower := refined.1
  have upperAtMostX : saved.interval.upper ≤ x := refined.2
  have lowerAtMostX := saved.interval.valid.trans upperAtMostX
  have upperAtMostOne := upperAtMostX.trans (order.le.trans yUpper)
  have lowerAtMostOne := saved.interval.valid.trans upperAtMostOne
  have upperNonnegative := lowerNonnegative.trans saved.interval.valid
  have widthPaid : slope * saved.interval.width ^ 2 ≤ tolerance :=
    initial.sufficientDepth_small slope tolerance forwardPositive.le tolerancePositive
  have imageWidth : saved.image.width ^ 2 ≤ slope * saved.interval.width ^ 2 := by
    change (saved.upperValue - saved.lowerValue) ^ 2 ≤ _
    rewrite [saved.lower_eq, saved.upper_eq]
    calc
      _ = (f saved.interval.upper - f saved.interval.lower) ^ 2 := by ring1
      _ ≤ _ := forward _ _ upperNonnegative upperAtMostOne lowerNonnegative lowerAtMostOne
  have approximated : (f saved.interval.lower - f y) ^ 2 ≤ tolerance := by
    have imageLower : saved.image.Contains saved.lowerValue :=
      ⟨Basic.le_refl _, saved.image.valid⟩
    have distance := parameter_sub_sq_le_width_sq saved.image imageLower saved.target_inside
    change (saved.lowerValue - -f y) ^ 2 ≤ saved.image.width ^ 2 at distance
    rewrite [saved.lower_eq] at distance
    change (-f saved.interval.lower - -f y) ^ 2 ≤ _ at distance
    calc
      _ = (-f saved.interval.lower - -f y) ^ 2 := by ring1
      _ ≤ saved.image.width ^ 2 := distance
      _ ≤ _ := imageWidth.trans widthPaid
  have lowerImage := maps _ lowerNonnegative lowerAtMostOne
  have inverseDistance := backward _ _ lowerImage.1 lowerImage.2 yImage.1 yImage.2
  rewrite [inverse _ lowerNonnegative lowerAtMostOne, inverse _ yLower yUpper] at inverseDistance
  have separated : gap ≤ (saved.interval.lower - y) ^ 2 := calc
    _ ≤ (y - saved.interval.lower) ^ 2 :=
      Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct order.le)
        (Arithmetic.sub_le_sub_left_direct lowerAtMostX y) 2
    _ = _ := by ring1
  have paid : inverseSlope * tolerance = budget :=
    (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ inversePositive.ne')
  have budgetLess : budget < gap := by
    apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := 2) _ twoPositive
    calc
      _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ twoPositive.ne'
      _ = gap * 1 := (Fraction.Field.mul_one_direct _).symm
      _ < _ := Arithmetic.mul_lt_mul_of_pos_left_direct gapPositive (by decide +kernel)
  have gapPaid := separated.trans (inverseDistance.trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct approximated inversePositive.le).trans_eq paid))
  exact budgetLess.2 gapPaid

/-- A unit map with a Lipschitz left inverse and upper starting value is nonincreasing. -/
public theorem antitone_of_lipschitz_leftInverse {x y : Rational}
    (xLower : 0 ≤ x) (yUpper : y ≤ 1) (order : x ≤ y) : f y ≤ f x := by
  by_cases reverse : y ≤ x
  · have same := order.antisymm reverse
    exact (congrArg f same).symm.le
  · exact (strictAnti_of_lipschitz_leftInverse start maps inverse forwardPositive inversePositive
      forward backward xLower yUpper ⟨order, reverse⟩).le

end Purelib.Data.Rat.Interval.Unit
