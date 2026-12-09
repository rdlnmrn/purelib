module
public import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-!
# Finite removal of a rational increment remainder

A local lower increment estimate with a quadratic remainder implies the
corresponding linear bound over the whole rational segment.
Each putative positive gap determines a finite midpoint-subdivision depth.
-/

public section

namespace Purelib.Data.Rat.Interval.Increment

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- The rational constant `2` is strictly positive. -/
private theorem two_pos : (0 : Fraction.Rational) < 2 := by decide +kernel

/-- The rational constant `2` is nonzero. -/
private theorem two_ne_zero : (2 : Fraction.Rational) ≠ 0 := two_pos.ne'

/-- The contraction factor `2 / 3` is strictly positive. -/
private theorem two_thirds_pos : (0 : Fraction.Rational) < (2 / 3 : Fraction.Rational) := by decide +kernel

/-- Doubling the midpoint `(x + y) / 2` recovers `x + y`, and both half-displacements agree. -/
private theorem midpoint_halves (x y : Fraction.Rational) :
    let middle := (x + y) / 2
    middle * 2 = x + y ∧ (x - middle) * 2 = x - y ∧ middle - y = x - middle := by
  intro middle
  have twiceMiddle : middle * 2 = x + y := Fraction.Field.div_mul_cancel_of_ne _ _ two_ne_zero
  have leftTwice : (x - middle) * 2 = x - y := by
    calc
      _ = x * 2 - middle * 2 := by ring1
      _ = _ := by rw [twiceMiddle]; ring1
  have rightEq : middle - y = x - middle := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := 2) two_ne_zero
    calc
      _ = middle * 2 - y * 2 := by ring1
      _ = x - y := by rw [twiceMiddle]; ring1
      _ = _ := leftTwice.symm
  exact ⟨twiceMiddle, leftTwice, rightEq⟩

/-- The midpoint of any two points inside an interval stays inside that interval. -/
private theorem midpoint_mem {interval : Interval.Bounds} {x y : Fraction.Rational}
    (xInside : interval.Contains x) (yInside : interval.Contains y) :
    interval.Contains ((x + y) / 2) := by
  have twiceMiddle := (midpoint_halves x y).1
  constructor
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) ?_ two_pos
    rw [twiceMiddle]
    exact (by ring1 : interval.lower * 2 = interval.lower + interval.lower).trans_le
      (Arithmetic.add_le_add_direct xInside.1 yInside.1)
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) ?_ two_pos
    rw [twiceMiddle]
    exact (Arithmetic.add_le_add_direct xInside.2 yInside.2).trans_eq (by ring1)

/-- Each finite midpoint subdivision contracts the retained quadratic remainder. -/
private theorem at_depth (value : Fraction.Rational → Fraction.Rational) (interval : Purelib.Data.Rat.Interval)
    (linear remainder : Fraction.Rational) (nonnegative : 0 ≤ remainder)
    (localBound : ∀ {first last}, interval.Contains first → interval.Contains last → last ≤ first →
      linear * (first - last) - remainder * (first - last) ^ 2 ≤ value first - value last)
    (depth : Nat) {first last : Fraction.Rational} (firstInside : interval.Contains first)
    (lastInside : interval.Contains last) (ordered : last ≤ first) :
    linear * (first - last) - remainder * (2 / 3 : Fraction.Rational) ^ depth * (first - last) ^ 2 ≤
      value first - value last := by
  induction depth generalizing first last with
  | zero =>
      simpa only [pow_zero, Fraction.Field.mul_one_direct] using localBound firstInside lastInside ordered
  | succ depth inductionHypothesis =>
      let segment : Purelib.Data.Rat.Interval := ⟨last, first, ordered⟩
      let middle := segment.midpoint
      have middleInside : interval.Contains middle :=
        ⟨lastInside.1.trans segment.midpoint_contains.1, segment.midpoint_contains.2.trans firstInside.2⟩
      have lastMiddle : last ≤ middle := segment.midpoint_contains.1
      have middleFirst : middle ≤ first := segment.midpoint_contains.2
      have middleComm : middle = (first + last) / 2 := by
        change (last + first) / 2 = (first + last) / 2
        rw [add_comm]
      have ⟨_, leftTwice, rightEq⟩ := midpoint_halves first last
      rw [← middleComm] at leftTwice rightEq
      have halves : (first - middle) ^ 2 + (middle - last) ^ 2 ≤
          (2 / 3 : Fraction.Rational) * (first - last) ^ 2 := by
        apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) _ two_pos
        calc
          _ = ((first - middle) * 2) ^ 2 := by rw [rightEq]; ring1
          _ = (first - last) ^ 2 := by rw [leftTwice]
          _ = 1 * (first - last) ^ 2 := by ring1
          _ ≤ ((2 / 3 : Fraction.Rational) * 2) * (first - last) ^ 2 :=
            Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel)
              (Arithmetic.sq_nonneg_direct _)
          _ = _ := by ring1
      have factorNonnegative : 0 ≤ remainder * (2 / 3 : Fraction.Rational) ^ depth :=
        Arithmetic.mul_nonneg_direct nonnegative
          (Arithmetic.pow_pos_direct two_thirds_pos depth).le
      have cost := Arithmetic.mul_le_mul_of_nonneg_left_direct halves factorNonnegative
      have firstBound := inductionHypothesis firstInside middleInside middleFirst
      have secondBound := inductionHypothesis middleInside lastInside lastMiddle
      have combined := Arithmetic.add_le_add_direct firstBound secondBound
      have combinedIdentity : (value first - value middle) + (value middle - value last) =
          value first - value last := by ring1
      rw [combinedIdentity] at combined
      have estimate : linear * (first - last) -
          (remainder * (2 / 3 : Fraction.Rational) ^ depth) *
            ((first - middle) ^ 2 + (middle - last) ^ 2) ≤ value first - value last := by
        have identity : (linear * (first - middle) - remainder * (2 / 3 : Fraction.Rational) ^ depth *
            (first - middle) ^ 2) + (linear * (middle - last) -
              remainder * (2 / 3 : Fraction.Rational) ^ depth * (middle - last) ^ 2) =
            linear * (first - last) - (remainder * (2 / 3 : Fraction.Rational) ^ depth) *
              ((first - middle) ^ 2 + (middle - last) ^ 2) := by ring1
        rw [identity] at combined
        exact combined
      have lower := Arithmetic.sub_le_sub_left_direct cost (linear * (first - last))
      have bound := lower.trans estimate
      rw [pow_succ]
      have identity : linear * (first - last) - remainder * ((2 / 3 : Fraction.Rational) ^ depth * (2 / 3)) *
          (first - last) ^ 2 = linear * (first - last) -
            (remainder * (2 / 3 : Fraction.Rational) ^ depth) *
              ((2 / 3 : Fraction.Rational) * (first - last) ^ 2) := by ring1
      rw [identity]
      exact bound

/-- Finite midpoint subdivision removes a quadratic lower-increment remainder.

The local estimate holds on every ordered pair of rational points in the
retained interval; the remainder coefficient need not be nonnegative. A
positive separating gap determines one finite depth whose contracted
remainder contradicts that gap without selecting a limit. -/
theorem remove_quadratic (value : Fraction.Rational → Fraction.Rational) (interval : Purelib.Data.Rat.Interval)
    (linear remainder : Fraction.Rational)
    (localBound : ∀ {first last}, interval.Contains first → interval.Contains last → last ≤ first →
      linear * (first - last) - remainder * (first - last) ^ 2 ≤ value first - value last)
    {first last : Fraction.Rational} (firstInside : interval.Contains first)
    (lastInside : interval.Contains last) (ordered : last ≤ first) :
    linear * (first - last) ≤ value first - value last := by
  let ceiling := max 0 remainder
  have ceilingNonnegative : 0 ≤ ceiling := Basic.le_max_left 0 remainder
  have localCeiling {a b : Fraction.Rational} (aInside : interval.Contains a)
      (bInside : interval.Contains b) (abOrdered : b ≤ a) :
      linear * (a - b) - ceiling * (a - b) ^ 2 ≤ value a - value b :=
    (Arithmetic.sub_le_sub_left_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right 0 remainder)
        (Arithmetic.sq_nonneg_direct (a - b)))
      (linear * (a - b))).trans (localBound aInside bInside abOrdered)
  apply Arithmetic.le_of_not_gt_direct
  intro contrary
  let gap := linear * (first - last) - (value first - value last)
  have positive : 0 < gap := Arithmetic.sub_pos_direct contrary
  have scaleNonnegative : 0 ≤ ceiling * (first - last) ^ 2 :=
    Arithmetic.mul_nonneg_direct ceilingNonnegative (Arithmetic.sq_nonneg_direct _)
  let depth := Depth.geometricDepth (ceiling * (first - last) ^ 2) (gap / 2)
  have small : (2 / 3 : Fraction.Rational) ^ depth * (ceiling * (first - last) ^ 2) ≤ gap / 2 :=
    Depth.geometricDepth_sufficient scaleNonnegative
      (Fraction.Order.Field.div_pos_direct positive two_pos)
  have halfLt : gap / 2 < gap := Fraction.Order.Field.half_lt_self positive
  have approximation := at_depth value interval linear ceiling ceilingNonnegative localCeiling depth
    firstInside lastInside ordered
  have lower := Arithmetic.sub_le_sub_left_direct small (linear * (first - last))
  have identity : linear * (first - last) - ceiling * (2 / 3 : Fraction.Rational) ^ depth * (first - last) ^ 2 =
      linear * (first - last) - (2 / 3 : Fraction.Rational) ^ depth * (ceiling * (first - last) ^ 2) := by ring1
  rw [identity] at approximation
  have gapBound := lower.trans approximation
  have impossible : linear * (first - last) - gap < linear * (first - last) - gap / 2 :=
    Arithmetic.sub_lt_sub_left_direct halfLt _
  have exactGap : linear * (first - last) - gap = value first - value last := by dsimp only [gap]; ring1
  rw [exactGap] at impossible
  exact (not_lt_of_ge gapBound) impossible

/-- Finite midpoint subdivision reduces the quartic increment allowance by the displayed two-thirds power.

At each natural depth, both endpoints remain in the original rational interval and the quadratic coefficient is
unchanged. -/
private theorem quartic_at_depth (cost : Fraction.Rational → Fraction.Rational → Fraction.Rational)
    (interval : Interval.Bounds)
    (splitCost : ∀ {x y}, interval.Contains x → interval.Contains y →
      cost x y ≤ 2 * (cost x ((x + y) / 2) + cost ((x + y) / 2) y))
    (quadratic quartic : Fraction.Rational) (quarticNonnegative : 0 ≤ quartic)
    (localBound : ∀ {x y}, interval.Contains x → interval.Contains y →
      cost x y ≤ quadratic * (x - y) ^ 2 + quartic * (x - y) ^ 4)
    (depth : Nat) {x y : Fraction.Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    cost x y ≤
      quadratic * (x - y) ^ 2 + quartic * (2 / 3 : Fraction.Rational) ^ depth * (x - y) ^ 4 := by
  induction depth generalizing x y with
  | zero => simpa only [pow_zero, Fraction.Field.mul_one_direct] using localBound xInside yInside
  | succ depth ih =>
      let middle := (x + y) / 2
      have middleInside : interval.Contains middle := midpoint_mem xInside yInside
      have ⟨_, leftTwice, rightEq⟩ := midpoint_halves x y
      have squareEq : 4 * (x - middle) ^ 2 = (x - y) ^ 2 := by
        calc
          _ = ((x - middle) * 2) ^ 2 := by ring1
          _ = _ := by rw [leftTwice]
      have fourthLe : 4 * (x - middle) ^ 4 ≤ (2 / 3 : Fraction.Rational) * (x - y) ^ 4 := by
        apply Arithmetic.le_of_mul_le_mul_right_direct (c := 4) ?_ (by decide +kernel)
        calc
          _ = ((x - middle) * 2) ^ 4 := by ring1
          _ = (x - y) ^ 4 := by rw [leftTwice]
          _ = 1 * (x - y) ^ 4 := by ring1
          _ ≤ ((2 / 3 : Fraction.Rational) * 4) * (x - y) ^ 4 :=
            Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel)
              (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct (x - y)) 2
              |>.trans_eq (by ring1))
          _ = _ := by ring1
      have rightBound := ih middleInside yInside
      rw [rightEq] at rightBound
      calc
        _ ≤ 2 * (cost x middle + cost middle y) := splitCost xInside yInside
        _ ≤ 2 * ((quadratic * (x - middle) ^ 2 +
            quartic * (2 / 3 : Fraction.Rational) ^ depth * (x - middle) ^ 4) +
            (quadratic * (x - middle) ^ 2 +
            quartic * (2 / 3 : Fraction.Rational) ^ depth * (x - middle) ^ 4)) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_direct (ih xInside middleInside) rightBound)
            two_pos.le
        _ = quadratic * (4 * (x - middle) ^ 2) + quartic * (2 / 3 : Fraction.Rational) ^ depth * (4 * (x - middle) ^ 4)
          := by
          ring1
        _ ≤ quadratic * (x - y) ^ 2 + quartic * (2 / 3 : Fraction.Rational) ^ depth * ((2 / 3 : Fraction.Rational) * (x
          - y) ^ 4) :=
          Arithmetic.add_le_add_direct ((congrArg (quadratic * ·) squareEq).le)
            (Arithmetic.mul_le_mul_of_nonneg_left_direct fourthLe
              (Arithmetic.mul_nonneg_direct quarticNonnegative (Arithmetic.pow_pos_direct
              two_thirds_pos depth).le))
        _ = _ := by rw [pow_succ]; ring1

/-- Remove a fourth-order remainder by finite midpoint subdivision.

At each midpoint the factor of two in the split preserves the quadratic bound.
The nonnegative part of the remainder decreases geometrically with the subdivision depth.
-/
theorem remove_quartic_of_split (cost : Fraction.Rational → Fraction.Rational → Fraction.Rational)
    (interval : Interval.Bounds)
    (splitCost : ∀ {x y}, interval.Contains x → interval.Contains y →
      cost x y ≤ 2 * (cost x ((x + y) / 2) + cost ((x + y) / 2) y))
    (quadratic quartic : Fraction.Rational)
    (localBound : ∀ {x y}, interval.Contains x → interval.Contains y →
      cost x y ≤ quadratic * (x - y) ^ 2 + quartic * (x - y) ^ 4)
    {x y : Fraction.Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    cost x y ≤ quadratic * (x - y) ^ 2 := by
  let ceiling := max 0 quartic
  have ceilingNonnegative : 0 ≤ ceiling := Basic.le_max_left 0 quartic
  have fourthNonnegative (difference : Fraction.Rational) : 0 ≤ difference ^ 4 :=
    (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct difference) 2).trans_eq (by ring1)
  have localCeiling {x y : Fraction.Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
      cost x y ≤ quadratic * (x - y) ^ 2 + ceiling * (x - y) ^ 4 :=
    (localBound xInside yInside).trans (Arithmetic.add_le_add_direct (Basic.le_refl _)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right 0 quartic) (fourthNonnegative (x - y))))
  apply Arithmetic.le_of_not_gt_direct
  intro contrary
  let gap := cost x y - quadratic * (x - y) ^ 2
  have gapPositive : 0 < gap := Arithmetic.sub_pos_direct contrary
  have scaleNonnegative : 0 ≤ ceiling * (x - y) ^ 4 :=
    Arithmetic.mul_nonneg_direct ceilingNonnegative (fourthNonnegative (x - y))
  let depth := Depth.geometricDepth (ceiling * (x - y) ^ 4) (gap / 2)
  have small : (2 / 3 : Fraction.Rational) ^ depth * (ceiling * (x - y) ^ 4) ≤ gap / 2 :=
    Depth.geometricDepth_sufficient scaleNonnegative (Field.div_pos_direct gapPositive two_pos)
  have halfLt : gap / 2 < gap := Field.half_lt_self gapPositive
  have impossible : cost x y < cost x y := by
    calc
      _ ≤ quadratic * (x - y) ^ 2 + ceiling * (2 / 3 : Fraction.Rational) ^ depth * (x - y) ^ 4 :=
        quartic_at_depth cost interval splitCost quadratic ceiling ceilingNonnegative localCeiling
          depth xInside yInside
      _ = quadratic * (x - y) ^ 2 + (2 / 3 : Fraction.Rational) ^ depth * (ceiling * (x - y) ^ 4) := by ring1
      _ ≤ quadratic * (x - y) ^ 2 + gap / 2 := Arithmetic.add_le_add_direct (Basic.le_refl _) small
      _ < quadratic * (x - y) ^ 2 + gap := Arithmetic.add_lt_add_left_direct halfLt _
      _ = _ := by dsimp [gap]; ring1
  exact (not_lt_of_ge (Basic.le_refl _)) impossible

end Purelib.Data.Rat.Interval.Increment

end
