module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Sign.Products
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
open Purelib.Data.Rat.Fraction.Order

section
public section

/-!
# Uniform local equality on rational intervals

A positive local radius allows finite midpoint subdivision to join any
two original parameters. A squared difference bound and a positive
squared-value floor make the sign locally constant.
-/

namespace Purelib.Data.Rat.Interval.Bounds

open Purelib.Data.Rat in
/-- Uniform local equality extends across a rational interval once the supplied finite contraction depth meets the
square-distance bound.

The proof repeatedly inserts rational midpoints inside the same interval. Each finite step contracts the squared
displacement enough to reach the given local equality hypothesis, then composes the two endpoint equalities. -/
private theorem eq_at_depth {Alpha : Type} (value : Fraction.Rational →
  Alpha)
    (interval : Bounds) (radius : Fraction.Rational)
    (localEq : ∀ {x y}, interval.Contains x → interval.Contains y →
      (x - y) ^ 2 ≤ radius → value x = value y)
    (depth : Nat) {x y : Fraction.Rational}
    (xInside : interval.Contains x) (yInside : interval.Contains y)
    (small : (2 / 3 : Fraction.Rational) ^ depth * (x - y) ^ 2 ≤ radius) :
    value x = value y := by
  induction depth generalizing x y with
  | zero => exact localEq xInside yInside (by simpa only [pow_zero, _root_.one_mul] using small)
  | succ depth ih =>
      let middle := (x + y) / 2
      have twiceMiddle : middle * 2 = x + y := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      have middleInside : interval.Contains middle := by
        constructor
        · apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) ?_ (by decide)
          rw [twiceMiddle]
          exact (by ring1 : interval.lower * 2 = interval.lower + interval.lower).trans_le
            (add_le_add xInside.1 yInside.1)
        · apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) ?_ (by decide)
          rw [twiceMiddle]
          exact (add_le_add xInside.2 yInside.2).trans_eq (by ring1)
      have leftTwice : (x - middle) * 2 = x - y := by
        calc
          _ = x * 2 - middle * 2 := by ring1
          _ = x - y := by rw [twiceMiddle]; ring1
      have leftWidth : (x - middle) ^ 2 ≤ (2 / 3 : Fraction.Rational) * (x - y) ^ 2 := by
        apply Arithmetic.le_of_mul_le_mul_right_direct (c := 4) ?_ (by decide)
        calc
          _ = ((x - middle) * 2) ^ 2 := by ring1
          _ = (x - y) ^ 2 := by rw [leftTwice]
          _ = 1 * (x - y) ^ 2 := by ring1
          _ ≤ ((2 / 3 : Fraction.Rational) * 4) * (x - y) ^ 2 :=
            Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide)
              (Arithmetic.sq_nonneg_direct _)
          _ = _ := by ring1
      have rightWidth : (middle - y) ^ 2 = (x - middle) ^ 2 := by
        apply congrArg (fun value : Fraction.Rational => value ^ 2)
        apply Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
        calc
          _ = middle * 2 - y * 2 := by ring1
          _ = (x + y) - y * 2 := by rw [twiceMiddle]
          _ = x - y := by ring1
          _ = _ := leftTwice.symm
      have leftSmall : (2 / 3 : Fraction.Rational) ^ depth * (x - middle) ^ 2 ≤ radius := by
        calc
          _ ≤ (2 / 3 : Fraction.Rational) ^ depth * ((2 / 3 : Fraction.Rational) * (x - y) ^ 2) :=
            Arithmetic.mul_le_mul_of_nonneg_left_direct leftWidth
              (Arithmetic.pow_pos_direct (by decide) depth).le
          _ = (2 / 3 : Fraction.Rational) ^ (depth + 1) * (x - y) ^ 2 := by rw [pow_succ]; ring1
          _ ≤ _ := small
      exact (ih xInside middleInside leftSmall).trans
        (ih middleInside yInside (by rw [rightWidth]; exact leftSmall))

open Purelib.Data.Rat in
/-- A function uniformly locally constant at a positive square-radius is constant on the whole retained rational
interval.

Compute a sufficient finite geometric depth from the endpoint square distance and the supplied positive radius. Repeated
midpoint subdivision transports local equality across the original interval without an infinite or compactness argument.
-/
theorem eq_of_uniform_local {Alpha : Type} (value : Fraction.Rational →
  Alpha)
    (interval : Bounds) {radius : Fraction.Rational} (positive : 0 < radius)
    (localEq : ∀ {x y}, interval.Contains x → interval.Contains y →
      (x - y) ^ 2 ≤ radius → value x = value y)
    {x y : Fraction.Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    value x = value y :=
  eq_at_depth value interval radius localEq
    (Depth.geometricDepth ((x - y) ^ 2) radius) xInside yInside
    (Depth.geometricDepth_sufficient (Arithmetic.sq_nonneg_direct _) positive)

open Purelib.Data.Rat.Fraction (Rational)

/-- A positive squared floor and a uniform squared Lipschitz bound fix the sign across the interval.

The original values at any two admitted parameters have equal nonnegativity
decisions. The supplied modulus determines a positive local radius, and
finite midpoint subdivision connects the two original observations.
-/
theorem sign_eq_of_squared_lower (interval : Bounds) (value : Rational → Rational)
    {floor slope : Rational} (positive : 0 < floor) (slopeNonnegative : 0 ≤ slope)
    (clearance : ∀ t, interval.Contains t → floor ≤ value t ^ 2)
    (variation : ∀ {x y}, interval.Contains x → interval.Contains y →
      (value x - value y) ^ 2 ≤ slope * (x - y) ^ 2)
    {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    decide (0 ≤ value x) = decide (0 ≤ value y) := by
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have denominatorPositive : 0 < slope + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct slopeNonnegative onePositive
  let radius := (floor / 2) / (slope + 1)
  have radiusPositive : 0 < radius :=
    Field.div_pos_direct (Field.div_pos_direct positive (by decide +kernel)) denominatorPositive
  have weighted : slope * radius < floor := calc
    _ ≤ (slope + 1) * radius := Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((show slope + 0 = slope by ring1).symm.trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) onePositive.le)) radiusPositive.le
    _ = floor / 2 := (Fraction.Field.mul_comm _ _).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne')
    _ < floor := Field.half_lt_self positive
  apply interval.eq_of_uniform_local (fun t => decide (0 ≤ value t)) radiusPositive
    (xInside := xInside) (yInside := yInside)
  intro left right leftInside rightInside close
  apply Sign.Products.nonnegative_sign_eq_of_mul_pos
  apply Sign.Products.mul_pos_of_sub_sq_lt_sq
  exact (variation leftInside rightInside).trans_lt
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct close slopeNonnegative).trans_lt
      (weighted.trans_le (clearance right rightInside)))

/-- A positive value at one admitted point remains positive at every admitted point.

The same uniform squared Lipschitz bound and positive squared floor
transport the sign from the original sample to the supplied parameter.
-/
theorem pos_of_squared_lower (interval : Bounds) (value : Rational → Rational)
    {floor slope : Rational} (positive : 0 < floor) (slopeNonnegative : 0 ≤ slope)
    (clearance : ∀ t, interval.Contains t → floor ≤ value t ^ 2)
    (variation : ∀ {x y}, interval.Contains x → interval.Contains y →
      (value x - value y) ^ 2 ≤ slope * (x - y) ^ 2)
    {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y)
    (samplePositive : 0 < value x) : 0 < value y := by
  have same := interval.sign_eq_of_squared_lower value positive slopeNonnegative clearance variation xInside yInside
  have nonnegative := of_decide_eq_true (same.symm.trans (decide_eq_true samplePositive.le))
  refine ⟨nonnegative, ?_⟩
  intro nonpositive
  have valueZero := Basic.le_antisymm _ _ nonpositive nonnegative
  have squarePositive := positive.trans_le (clearance y yInside)
  rewrite [valueZero, show (0 : Rational) ^ 2 = 0 by decide +kernel] at squarePositive
  exact squarePositive.2 (Basic.le_refl _)
end Purelib.Data.Rat.Interval.Bounds

end
