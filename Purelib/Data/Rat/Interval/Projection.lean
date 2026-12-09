module
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-! Exact projection onto a closed rational interval, including singleton intervals.
The projected point attains the computed squared distance, and a finite
normalized parameter realizes it between the original interval endpoints. -/

public section

namespace Purelib.Data.Rat.Interval.Bounds

open Purelib.Data.Rat
open Purelib.Geometry.Rational

/-- The closed interval between two rational endpoints in either order. -/
@[expose] def ofEndpoints (first last : Fraction.Rational) : Bounds where
  lower := min first last
  upper := max first last
  valid := (Fraction.Order.Basic.min_le_left _ _).trans (Fraction.Order.Basic.le_max_left _ _)

/-- The first original endpoint belongs to its closed endpoint interval. -/
theorem first_contains (first last : Fraction.Rational) :
    (ofEndpoints first last).Contains first :=
  ⟨Fraction.Order.Basic.min_le_left _ _, Fraction.Order.Basic.le_max_left _ _⟩

/-- The last original endpoint belongs to its closed endpoint interval. -/
theorem last_contains (first last : Fraction.Rational) :
    (ofEndpoints first last).Contains last :=
  ⟨Fraction.Order.Basic.min_le_right _ _, Fraction.Order.Basic.le_max_right _ _⟩

/-- A unit-parameter affine combination of two interval members remains in the same interval. -/
theorem affine_contains {interval : Bounds} {first last parameter : Fraction.Rational}
    (firstInside : interval.Contains first) (lastInside : interval.Contains last)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    interval.Contains (first + (last - first) * parameter) := by
  have bounded := Box.coordinate_between firstInside lastInside inside
  rw [Fraction.mul_comm parameter (last - first)] at bounded
  exact bounded

/-- Project a rational point to the nearer endpoint when it lies outside the interval. -/
@[expose] def clamp (interval : Bounds) (point : Fraction.Rational) : Fraction.Rational :=
  if point < interval.lower then interval.lower
  else if interval.upper < point then interval.upper else point

/-- The projected point lies in the original closed interval. -/
theorem clamp_contains (interval : Bounds) (point : Fraction.Rational) :
    interval.Contains (interval.clamp point) := by
  unfold clamp
  split
  · exact ⟨Fraction.Order.Basic.le_refl _, interval.valid⟩
  · rename_i below
    split
    · exact ⟨interval.valid, Fraction.Order.Basic.le_refl _⟩
    · rename_i above
      exact ⟨Order.Arithmetic.le_of_not_gt_direct below,
        Order.Arithmetic.le_of_not_gt_direct above⟩

/-- Projection preserves every point already contained in the interval. -/
theorem clamp_eq_of_contains {interval : Bounds} {point : Fraction.Rational}
    (inside : interval.Contains point) : interval.clamp point = point := by
  unfold clamp
  rw [ite_eq_right (fun below => below.not_ge inside.1), ite_eq_right (fun above => above.not_ge inside.2)]

/-- The exact squared distance from a rational point to its interval projection. -/
@[expose] def squaredDistance (interval : Bounds) (point : Fraction.Rational) : Fraction.Rational :=
  (point - interval.clamp point) ^ 2

/-- The computed squared distance is nonnegative. -/
theorem squaredDistance_nonneg (interval : Bounds) (point : Fraction.Rational) :
    0 ≤ interval.squaredDistance point :=
  Order.Arithmetic.sq_nonneg_direct _

/-- Projection attains the smallest squared distance among the interval's rational points. -/
theorem squaredDistance_le {interval : Bounds} {point candidate : Fraction.Rational}
    (inside : interval.Contains candidate) :
    interval.squaredDistance point ≤ (candidate - point) ^ 2 := by
  unfold squaredDistance clamp
  split
  · rename_i below
    have bound := Order.Arithmetic.pow_le_pow_direct
      (Order.Arithmetic.sub_nonneg_direct below.le)
      (Order.Arithmetic.sub_le_sub_direct inside.1 (Fraction.Order.Basic.le_refl point)) 2
    have reversed : (point - interval.lower) ^ 2 = (interval.lower - point) ^ 2 := by ring1
    rw [reversed]
    exact bound
  · split
    · rename_i above
      have bound := Order.Arithmetic.pow_le_pow_direct
        (Order.Arithmetic.sub_nonneg_direct above.le)
        (Order.Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl point) inside.2) 2
      have reversed : (candidate - point) ^ 2 = (point - candidate) ^ 2 := by ring1
      rw [reversed]
      exact bound
    · rw [show point - point = (0 : Fraction.Rational) by ring1]
      exact Order.Arithmetic.sq_nonneg_direct _

/-- A zero computed distance means that the original point belongs to the interval. -/
theorem contains_of_squaredDistance_zero {interval : Bounds} {point : Fraction.Rational}
    (zero : interval.squaredDistance point = 0) : interval.Contains point := by
  have difference := (Order.Arithmetic.sq_eq_zero_direct (point - interval.clamp point)).mp zero
  have equal : point = interval.clamp point := by
    calc
      point = (point - interval.clamp point) + interval.clamp point := by ring1
      _ = interval.clamp point := by rw [difference, Fraction.zero_add]
  rw [equal]
  exact interval.clamp_contains point

/-- A point outside the interval has strictly positive computed squared distance. -/
theorem squaredDistance_positive {interval : Bounds} {point : Fraction.Rational}
    (outside : ¬ interval.Contains point) : 0 < interval.squaredDistance point :=
  Order.Arithmetic.exact_rational_sq_pos (fun zero =>
    outside (contains_of_squaredDistance_zero (by
      change (point - interval.clamp point) ^ 2 = 0
      rw [zero]
      rfl)))

/-- Compute a unit-interval parameter realizing the projected point, with zero for a singleton interval. -/
@[expose] def projectParameter (interval : Bounds) (point : Fraction.Rational) : Fraction.Rational :=
  if interval.lower < interval.upper then
    (interval.clamp point - interval.lower) / (interval.upper - interval.lower)
  else 0

/-- The computed projection parameter lies in the closed unit interval. -/
theorem projectParameter_inside (interval : Bounds) (point : Fraction.Rational) :
    0 ≤ interval.projectParameter point ∧ interval.projectParameter point ≤ 1 := by
  unfold projectParameter
  split
  · rename_i ordered
    exact Fraction.Order.Field.fraction_inside ordered (interval.clamp_contains point)
  · exact ⟨Fraction.Order.Basic.le_refl _, by decide⟩

/-- The original interval's affine parametrization at the computed parameter is its projected point. -/
theorem projectParameter_value (interval : Bounds) (point : Fraction.Rational) :
    interval.lower + (interval.upper - interval.lower) * interval.projectParameter point =
      interval.clamp point := by
  unfold projectParameter
  split
  · rename_i ordered
    rw [Fraction.mul_comm (interval.upper - interval.lower),
      Fraction.Field.div_mul_cancel_of_ne _ _ (Order.Arithmetic.sub_pos_direct ordered).ne']
    ring1
  · rename_i ordered
    have collapsed : interval.upper = interval.lower :=
      Fraction.Order.Basic.le_antisymm _ _
        (Order.Arithmetic.le_of_not_gt_direct ordered) interval.valid
    have inside := interval.clamp_contains point
    change interval.lower ≤ interval.clamp point ∧ interval.clamp point ≤ interval.upper at inside
    rw [collapsed] at inside
    have projected := Fraction.Order.Basic.le_antisymm _ _ inside.2 inside.1
    rw [projected]
    ring1

/-- Compute a projection parameter in the original endpoint order, preserving reversed and stationary segments. -/
@[expose] def orientedProjectParameter (first last point : Fraction.Rational) : Fraction.Rational :=
  if first ≤ last then (ofEndpoints first last).projectParameter point
  else 1 - (ofEndpoints first last).projectParameter point

/-- The oriented projection parameter lies in the closed unit interval in either traversal direction. -/
theorem orientedProjectParameter_inside (first last point : Fraction.Rational) :
    0 ≤ orientedProjectParameter first last point ∧ orientedProjectParameter first last point ≤ 1 := by
  have inside := (ofEndpoints first last).projectParameter_inside point
  unfold orientedProjectParameter
  split
  · exact inside
  · refine ⟨Order.Arithmetic.sub_nonneg_direct inside.2, ?_⟩
    have bound := Order.Arithmetic.sub_le_sub_direct
      (Fraction.Order.Basic.le_refl (1 : Fraction.Rational)) inside.1
    exact bound

/-- The oriented affine segment at the computed parameter is the same retained interval projection. -/
theorem orientedProjectParameter_value (first last point : Fraction.Rational) :
    first + (last - first) * orientedProjectParameter first last point =
      (ofEndpoints first last).clamp point := by
  have value := (ofEndpoints first last).projectParameter_value point
  change min first last + (max first last - min first last) * (ofEndpoints first last).projectParameter point =
    (ofEndpoints first last).clamp point at value
  unfold orientedProjectParameter
  split
  · rename_i ordered
    rw [Fraction.Order.Basic.min_eq_left ordered, Fraction.Order.Basic.max_eq_right ordered] at value
    exact value
  · rename_i ordered
    have reversed := (Order.Arithmetic.lt_of_not_ge_direct ordered).le
    rw [Fraction.Order.Basic.min_eq_right reversed, Fraction.Order.Basic.max_eq_left reversed] at value
    calc
      first + (last - first) * (1 - (ofEndpoints first last).projectParameter point) =
          last + (first - last) * (ofEndpoints first last).projectParameter point := by ring1
      _ = (ofEndpoints first last).clamp point := value

end Purelib.Data.Rat.Interval.Bounds
