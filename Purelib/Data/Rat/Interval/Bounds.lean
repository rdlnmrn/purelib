module
public import Purelib.Data.Rat.Fraction.Square
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

/-!
# Endpoint-square bounds for rational intervals

Endpoint squares bound every retained coordinate between those endpoints.
The same scalar comparison controls interval differences and refinement.
-/

open Purelib
open Purelib.Data.Rat

namespace Purelib.Geometry.Rational.Box

/-- A rational between two endpoints has square at most the larger endpoint square.

The two retained endpoint comparisons locate the original rational value.
Its sign chooses the nonnegative endpoint or the negated nonpositive endpoint,
and direct multiplication comparisons bound its square. -/
public theorem sq_le_endpoint_max {lower value upper : Fraction.Rational}
    (hlower : lower ≤ value) (hupper : value ≤ upper) :
    value ^ 2 ≤ max (lower ^ 2) (upper ^ 2) := by
  by_cases hvalue : 0 ≤ value
  · have hupperNonnegative : 0 ≤ upper := hvalue.trans hupper
    have hfirst : value * value ≤ upper * value :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct hupper hvalue
    have hsecond : value * upper ≤ upper * upper :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        hupper hupperNonnegative
    have hsquare : value ^ 2 ≤ upper ^ 2 := by
      rw [pow_two, pow_two]
      exact hfirst.trans (by
        rw [Fraction.Field.mul_comm upper value]
        exact hsecond)
    exact hsquare.trans (Basic.le_max_right _ _)
  · have hvalueNonpositive : value ≤ 0 :=
      Arithmetic.le_of_not_gt_direct fun positive => hvalue positive.1
    have hlowerNonpositive : lower ≤ 0 := hlower.trans hvalueNonpositive
    have hneg : -value ≤ -lower := Arithmetic.neg_le_neg_direct hlower
    have hnegValueNonnegative : 0 ≤ -value := by
      have comparison := Arithmetic.neg_le_neg_direct hvalueNonpositive
      rw [show -(0 : Fraction.Rational) = 0 by decide] at comparison
      exact comparison
    have hnegLowerNonnegative : 0 ≤ -lower := by
      have comparison := Arithmetic.neg_le_neg_direct hlowerNonpositive
      rw [show -(0 : Fraction.Rational) = 0 by decide] at comparison
      exact comparison
    have hfirst : (-value) * (-value) ≤ (-lower) * (-value) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        hneg hnegValueNonnegative
    have hsecond : (-value) * (-lower) ≤ (-lower) * (-lower) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        hneg hnegLowerNonnegative
    have hsquare : value ^ 2 ≤ lower ^ 2 := by
      rw [pow_two, pow_two]
      calc
        value * value = (-value) * (-value) := by ring1
        _ ≤ (-lower) * (-value) := hfirst
        _ = (-value) * (-lower) := Fraction.Field.mul_comm _ _
        _ ≤ (-lower) * (-lower) := hsecond
        _ = lower * lower := by ring1
    exact hsquare.trans (Basic.le_max_left _ _)

end Purelib.Geometry.Rational.Box

namespace Purelib.Data.Rat.Interval

/-- The squared difference of two contained rationals is at most the squared interval width.

Both original values lie between the same ordered interval endpoints.
Their difference lies between the negative and positive interval width,
so its square is at most the retained width square. -/
public theorem parameter_sub_sq_le_width_sq
    (interval : Bounds) {left right : Fraction.Rational}
    (leftInside : interval.Contains left)
    (rightInside : interval.Contains right) :
    (left - right) ^ 2 ≤
      (Bounds.width interval) ^ 2 := by
  let width := Bounds.width interval
  have lower : -width ≤ left - right := by
    dsimp only [width, Bounds.width]
    calc
      -(interval.upper - interval.lower) =
          interval.lower + -interval.upper := by ring1
      _ ≤ left + -right := add_le_add leftInside.1
        (Arithmetic.neg_le_neg_direct rightInside.2)
      _ = left - right := by ring1
  have upper : left - right ≤ width := by
    dsimp only [width, Bounds.width]
    calc
      left - right = left + -right := by ring1
      _ ≤ interval.upper + -interval.lower := add_le_add leftInside.2
        (Arithmetic.neg_le_neg_direct rightInside.1)
      _ = interval.upper - interval.lower := by ring1
  have square := Geometry.Rational.Box.sq_le_endpoint_max lower upper
  have negSquare : (-width) ^ 2 = width ^ 2 := by ring1
  rw [negSquare, Basic.max_self] at square
  exact square

/-- Opposite endpoint signs bound every squared residual by the squared Lipschitz factor times the squared width.

Only the two endpoint-to-reading differences need estimates. The reading and the endpoint
on the opposite side of zero are at least the reading's magnitude apart. -/
public theorem residual_sq_le_of_endpoint_signs (interval : Bounds) (f : Fraction.Rational → Fraction.Rational)
    {x factor : Fraction.Rational} (inside : interval.Contains x) (nonnegative : 0 ≤ factor)
    (lip : ∀ {y}, interval.Contains y → (f y - f x) ^ 2 ≤ factor * (y - x) ^ 2)
    (signs : (f interval.lower ≤ 0 ∧ 0 ≤ f interval.upper) ∨ (f interval.upper ≤ 0 ∧ 0 ≤ f interval.lower)) :
    (f x) ^ 2 ≤ factor * interval.width ^ 2 := by
  have bound {y} (hy : interval.Contains y) (opposite : f y * f x ≤ 0) :=
    (Rat.Bounds.Square.right_sq_le_sub_sq_of_mul_nonpos opposite).trans ((lip hy).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (parameter_sub_sq_le_width_sq interval hy inside) nonnegative))
  have straddle {a b} (ha : interval.Contains a) (hb : interval.Contains b) (lo : f a ≤ 0) (hi : 0 ≤ f b) :
      (f x) ^ 2 ≤ factor * interval.width ^ 2 := by
    rcases le_total 0 (f x) with hx | hx
    · exact bound ha ((Arithmetic.mul_le_mul_of_nonneg_right_direct lo hx).trans_eq (Fraction.Field.zero_mul_direct _))
    · exact bound hb ((Arithmetic.mul_le_mul_of_nonneg_left_direct hx hi).trans_eq (Fraction.Field.mul_zero_direct _))
  have lo : interval.Contains interval.lower := ⟨le_rfl, interval.valid⟩
  have hi : interval.Contains interval.upper := ⟨interval.valid, le_rfl⟩
  exact signs.elim (fun h => straddle lo hi h.1 h.2) (fun h => straddle hi lo h.1 h.2)

end Purelib.Data.Rat.Interval

namespace Purelib.Data.Rat.Interval.Bounds

/-- Compute the maximum of the two retained endpoint squares.

The original lower and upper endpoints retain their reduced-fraction
certificates. Direct coordinate squaring computes their canonical squares
without cross-cancellation before the unchanged maximum comparison. -/
@[expose] public def squareBound (interval : Bounds) : Fraction.Rational :=
  max (Fraction.square interval.lower) (Fraction.square interval.upper)

/-- The direct endpoint-square bound equals the maximum of the original endpoint powers.

Both original canonical rational endpoints are retained. The original
reduced-fraction square law identifies their direct products with the
same second powers before the unchanged maximum is applied. -/
public theorem squareBound_eq (interval : Bounds) :
    interval.squareBound = max (interval.lower ^ 2) (interval.upper ^ 2) := by
  unfold squareBound
  rewrite [Fraction.square_eq_mul, Fraction.square_eq_mul, pow_two, pow_two]
  rfl

/-- The endpoint-square bound is nonnegative.

The lower endpoint square is nonnegative and lies below the retained
maximum, giving the same scalar square bound a nonnegative floor. -/
public theorem squareBound_nonneg (interval : Bounds) : 0 ≤ interval.squareBound := by
  rewrite [squareBound_eq]
  exact (Arithmetic.sq_nonneg_direct interval.lower).trans
    (Basic.le_max_left _ _)

/-- The square of a contained rational is at most the interval's endpoint-square bound.

The retained containment comparisons bound the original coordinate
between both endpoints. Its square is below their retained maximum. -/
public theorem sq_le_squareBound {interval : Bounds} {x : Fraction.Rational}
    (inside : interval.Contains x) : x ^ 2 ≤ interval.squareBound := by
  rewrite [squareBound_eq]
  exact Geometry.Rational.Box.sq_le_endpoint_max inside.1 inside.2

/-- Endpoint refinement cannot increase the interval's square bound.

The inner endpoints lie in the original outer interval. Their square
bounds combine under the same maximum operation to compare the two intervals. -/
public theorem squareBound_le_of_refines {interval root : Bounds}
    (refines : interval.Refines root) :
    interval.squareBound ≤ root.squareBound := by
  rewrite [squareBound_eq]
  apply Basic.max_le
  · exact root.sq_le_squareBound ⟨refines.1, interval.valid.trans refines.2⟩
  · exact root.sq_le_squareBound ⟨refines.1.trans interval.valid, refines.2⟩

end Purelib.Data.Rat.Interval.Bounds
