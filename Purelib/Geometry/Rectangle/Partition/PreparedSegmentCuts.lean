module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine

public import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Tactic.Ring

/-!
# Exact geometric cuts of affine edges by a rectangular model grid

The parameter partition includes every crossing of a cached grid coordinate.
Its adjacent pieces have computably located coarse cells, including reversed,
stationary and boundary-aligned edges. The exact coordinate specification links
each crossing parameter to its original cut and bounds each adjacent segment
endpoint through the same retained cell boundaries.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Field (mul_right_cancel_of_ne div_mul_cancel_of_ne)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Normalization

open Purelib.Riemann.Integration
open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate Gaussian Box)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Data.Gaussian.Basic (add_re add_im mul_re mul_im sub_re sub_im)
open Purelib.Data.Rat.Fraction.Order

/-- Evaluate the affine segment between two Gaussian rational endpoints. -/
@[expose] def point (first last : Gaussian) (parameter : Coordinate) :
  Gaussian :=
  ⟨first.re + parameter * (last.re - first.re), first.im + parameter * (last.im - first.im)⟩

/-- The segment at parameter zero is its first endpoint. -/
theorem point_zero (first last : Gaussian) : point first last 0 = first := by
  apply Gaussian.Basic.ext <;> change _ + 0 * _ = _ <;> ring1

/-- The segment at parameter one is its last endpoint. -/
theorem point_one (first last : Gaussian) : point first last 1 = last := by
  apply Gaussian.Basic.ext <;> change _ + 1 * (_ - _) = _ <;> ring1

/-- The coordinate segment agrees with the Gaussian affine-line expression. -/
theorem point_eq_line (first last : Gaussian) (parameter : Coordinate) :
    point first last parameter = Affine.line first (last - first) parameter := by
  apply Gaussian.Basic.ext <;>
    simp only [point, Affine.line, Gaussian.Cast.ofCoordinate_re,
      Gaussian.Cast.ofCoordinate_im, add_re, add_im, mul_re,
        mul_im, sub_re, sub_im] <;> ring1

/-- Restricting the parameter interval agrees with the segment between its evaluated endpoints. -/
theorem point_affine (first last : Gaussian) (lower upper parameter :
  Coordinate) :
    point first last (lower + parameter * (upper - lower)) =
      point (point first last lower) (point first last
        upper) parameter := by
  apply Gaussian.Basic.ext <;> dsimp only [point] <;> ring1

/-- Compute the parameter of each axis-cut crossing for a nonzero velocity.

A stationary coordinate returns an empty crossing list; moving coordinates retain every supplied cut through exact
rational division. -/
@[expose] def crossings (start velocity : Coordinate) (cuts : List
  Coordinate) : List Coordinate :=
  if velocity = 0 then [] else cuts.map fun cut => (cut - start) / velocity

/-- The crossing list has no more entries than its cut list.

A stationary coordinate returns no entries; for a moving coordinate the original map contributes exactly one crossing
per supplied cut. -/
theorem crossings_length (start velocity : Coordinate) (cuts : List
  Coordinate) :
    (crossings start velocity cuts).length ≤ cuts.length := by
  unfold crossings
  split
  · exact Nat.zero_le _
  · rw [Map.length_map]

/-- Including more coordinate cuts includes all previous crossing parameters.

A stationary velocity has no crossings. Otherwise each original cut witness is transferred to the larger cut list while
its exact division readback remains unchanged. -/
theorem crossings_mono (start velocity : Coordinate) {first last : List
  Coordinate}
    (included : ∀ cut ∈ first, cut ∈ last) :
    ∀ parameter ∈ crossings start velocity first, parameter ∈ crossings start
      velocity last := by
  intro parameter member
  unfold crossings at member ⊢
  by_cases zero : velocity = 0
  · rewrite [ite_eq_left zero] at member
    exact (List.not_mem_nil member).elim
  · rewrite [ite_eq_right zero] at member ⊢
    obtain ⟨cut, present, equal⟩ := Map.mem_map.mp member
    exact Map.mem_map.mpr ⟨cut, included cut present, equal⟩

/-- A computed crossing parameter evaluates exactly to its coordinate cut. -/
theorem crossing_eq (start velocity cut : Coordinate) (nonzero : velocity ≠ 0) :
    start + ((cut - start) / velocity) * velocity = cut := by
  rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  ring1

/-- The midpoint of a proper parameter interval lies strictly between its endpoints. -/
theorem midpoint_bounds (interval : Interval) :
    interval.lower < (interval.lower + interval.upper) / 2 ∧
      (interval.lower + interval.upper) / 2 < interval.upper := by
  have ordered : interval.lower < interval.upper := interval.ordered
  constructor
  · apply (Field.lt_div_iff_pos (by decide : (0 : Coordinate) < 2)).mpr
    exact (show interval.lower * 2 = interval.lower + interval.lower by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct ordered interval.lower)
  · apply (Field.div_lt_iff_pos (by decide : (0 : Coordinate) < 2)).mpr
    exact (Arithmetic.add_lt_add_right_direct ordered interval.upper).trans_eq
      (show interval.upper + interval.upper = interval.upper * 2 by ring1)

/-- For positive velocity, midpoint containment and absence of boundary crossings imply containment of both endpoints.

The supplied crossing equations and outside disjunctions retain the exact lower and upper cell boundaries. -/
private theorem increasing_bounds {start velocity lower upper lowCut highCut : Coordinate}
    (positive : 0 < velocity) (interval : Interval)
    (lowEq : start + lowCut * velocity = lower) (highEq : start + highCut * velocity = upper)
    (lowOutside : lowCut ≤ interval.lower ∨ interval.upper ≤ lowCut)
    (highOutside : highCut ≤ interval.lower ∨ interval.upper ≤ highCut)
    (middleInside : lower ≤ start + ((interval.lower + interval.upper) / 2) * velocity ∧
      start + ((interval.lower + interval.upper) / 2) * velocity ≤ upper) :
    (lower ≤ start + interval.lower * velocity ∧ start + interval.lower * velocity ≤ upper) ∧
      (lower ≤ start + interval.upper * velocity ∧ start + interval.upper * velocity ≤ upper) := by
  have mid := midpoint_bounds interval
  have lowerBound : lower ≤ start + interval.lower * velocity := by
    rcases lowOutside with before | after
    · exact lowEq.symm.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl
        start)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct before positive.le))
    · have crossed := (Arithmetic.add_lt_add_left_direct
        (Arithmetic.mul_lt_mul_of_pos_right_direct (mid.2.trans_le after) positive) start).trans_eq
          lowEq
      exact (not_lt_of_ge middleInside.1 crossed).elim
  have upperBound : start + interval.upper * velocity ≤ upper := by
    rcases highOutside with before | after
    · have crossed := highEq.symm.trans_lt (Arithmetic.add_lt_add_left_direct
        (Arithmetic.mul_lt_mul_of_pos_right_direct (before.trans_lt mid.1) positive) start)
      exact (not_lt_of_ge middleInside.2 crossed).elim
    · exact (Arithmetic.add_le_add_direct (Basic.le_refl start)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct after positive.le)).trans_eq highEq
  have ordered : start + interval.lower * velocity ≤ start + interval.upper * velocity :=
    Arithmetic.add_le_add_direct (Basic.le_refl start)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct interval.ordered.le positive.le)
  exact ⟨⟨lowerBound, ordered.trans upperBound⟩, ⟨lowerBound.trans ordered, upperBound⟩⟩

/-- A retained midpoint location bounds both closed interval endpoints.

Every crossing of either original cell boundary belongs to the retained cut
list, so the partition excludes internal boundary crossings. Stationary and
both signed velocity cases preserve those exact boundaries and parameters. -/
theorem coordinate_bounds {cuts : List Coordinate}
    (partition : AxisPartition 0 1 cuts) {interval : Interval}
    (member : interval ∈ partition.intervals) (start velocity lower upper : Coordinate)
    (included : ∀ cut ∈ [lower, upper], ∀ parameter ∈ crossings start velocity [cut], parameter ∈
      cuts)
    (middleInside : lower ≤ start + ((interval.lower + interval.upper) / 2) * velocity ∧
      start + ((interval.lower + interval.upper) / 2) * velocity ≤ upper) :
    (lower ≤ start + interval.lower * velocity ∧ start + interval.lower * velocity ≤ upper) ∧
      (lower ≤ start + interval.upper * velocity ∧ start + interval.upper * velocity ≤ upper) := by
  if zero : velocity = 0 then
    have scalar (parameter : Coordinate) : start + parameter * velocity = start := by
      rewrite [zero]
      exact show start + parameter * (0 : Coordinate) = start from by ring1
    rewrite [scalar] at middleInside
    rewrite [scalar, scalar]
    exact ⟨middleInside, middleInside⟩
  else
    have outside (cut : Coordinate) (present : cut ∈ [lower, upper]) :
        (cut - start) / velocity ≤ interval.lower ∨ interval.upper ≤ (cut - start) / velocity := by
      apply partition.cut_outside member
      apply included cut present
      unfold crossings
      rewrite [ite_eq_right zero]
      exact Map.mem_map.mpr ⟨cut, List.mem_cons_self, rfl⟩
    have low := outside lower (by exact List.mem_cons_self)
    have high := outside upper (by exact List.mem_cons_of_mem _ List.mem_cons_self)
    rcases lt_trichotomy 0 velocity with positive | equal | negative
    · exact increasing_bounds positive interval (crossing_eq start velocity
        lower zero)
        (crossing_eq start velocity upper zero) low high middleInside
    · exact (zero equal.symm).elim
    · have reflected (parameter : Coordinate) :
          -start + parameter * (-velocity) = -(start + parameter * velocity) := by ring1
      have lowEq : -start + ((upper - start) / velocity) * (-velocity) = -upper :=
        (reflected _).trans (congrArg Neg.neg (crossing_eq start velocity upper zero))
      have highEq : -start + ((lower - start) / velocity) * (-velocity) = -lower :=
        (reflected _).trans (congrArg Neg.neg (crossing_eq start velocity lower zero))
      have negativeMiddle : -upper ≤ -start + ((interval.lower + interval.upper) / 2) * (-velocity) ∧
          -start + ((interval.lower + interval.upper) / 2) * (-velocity) ≤ -lower := by
        rewrite [reflected]
        exact ⟨Arithmetic.neg_le_neg_direct middleInside.2,
          Arithmetic.neg_le_neg_direct middleInside.1⟩
      have positive : 0 < -velocity := by
        have flipped := Arithmetic.neg_lt_neg_direct negative
        have zeroNeg : -(0 : Coordinate) = 0 := by ring1
        rewrite [zeroNeg] at flipped
        exact flipped
      have reversed := increasing_bounds positive interval lowEq highEq high low negativeMiddle
      rewrite [reflected, reflected] at reversed
      exact ⟨⟨(Arithmetic.neg_le_neg_iff_direct _ _).mp reversed.1.2,
          (Arithmetic.neg_le_neg_iff_direct _ _).mp reversed.1.1⟩,
        ⟨(Arithmetic.neg_le_neg_iff_direct _ _).mp reversed.2.2,
          (Arithmetic.neg_le_neg_iff_direct _ _).mp reversed.2.1⟩⟩

/-- Absence of the actual zero crossing preserves a nonnegative midpoint sign throughout a closed cell. -/
private theorem nonnegative_of_root (interval : Interval) (start velocity root : Coordinate)
    (nonzero : velocity ≠ 0) (rootEq : start + root * velocity = 0)
    (outside : root ≤ interval.lower ∨ interval.upper ≤ root)
    (middle : 0 ≤ start + ((interval.lower + interval.upper) / 2) * velocity)
    (parameter : Coordinate) (inside : interval.lower ≤ parameter ∧ parameter ≤ interval.upper) :
    0 ≤ start + parameter * velocity := by
  have midpoint := midpoint_bounds interval
  rcases lt_trichotomy 0 velocity with positive | zero | negative
  · rcases outside with before | after
    · exact rootEq.symm.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl start)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (before.trans inside.1) positive.le))
    · have crossed := (Arithmetic.add_lt_add_left_direct
        (Arithmetic.mul_lt_mul_of_pos_right_direct (midpoint.2.trans_le after) positive) start).trans_eq rootEq
      exact (not_lt_of_ge middle crossed).elim
  · exact (nonzero zero.symm).elim
  · rcases outside with before | after
    · have reflected := Arithmetic.neg_lt_neg_direct
        (Arithmetic.mul_lt_mul_of_pos_right_direct (before.trans_lt midpoint.1)
          (show 0 < -velocity from by
            have opposite := Arithmetic.neg_lt_neg_direct negative
            rewrite [show -(0 : Coordinate) = 0 by ring1] at opposite
            exact opposite))
      have left : -(((interval.lower + interval.upper) / 2) * (-velocity)) =
          ((interval.lower + interval.upper) / 2) * velocity := by ring1
      have right : -(root * (-velocity)) = root * velocity := by ring1
      rewrite [left, right] at reflected
      have crossed := (Arithmetic.add_lt_add_left_direct reflected start).trans_eq rootEq
      exact (not_lt_of_ge middle crossed).elim
    · exact rootEq.symm.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl start)
        (Arithmetic.mul_le_mul_of_nonpositive_right (inside.2.trans after) negative.le))

/-- A retained zero cut and nonnegative midpoint certify the same affine coordinate on the whole closed cell.

The only possible zero parameter is the original computed crossing. Its
membership in the supplied partition cuts excludes an interior sign change.
Stationary coordinates retain their original constant value.
-/
theorem coordinate_nonnegative {cuts : List Coordinate} (partition : AxisPartition 0 1 cuts)
    {interval : Interval} (member : interval ∈ partition.intervals) (start velocity : Coordinate)
    (included : ∀ parameter ∈ crossings start velocity [0], parameter ∈ cuts)
    (middle : 0 ≤ start + ((interval.lower + interval.upper) / 2) * velocity)
    (parameter : Coordinate) (inside : interval.lower ≤ parameter ∧ parameter ≤ interval.upper) :
    0 ≤ start + parameter * velocity := by
  if zero : velocity = 0 then
    have constant (time : Coordinate) : start + time * velocity = start := by rewrite [zero]; ring1
    rewrite [constant] at middle
    rewrite [constant]
    exact middle
  else
    have present : (0 - start) / velocity ∈ cuts := by
      apply included
      dsimp only [crossings]
      rewrite [ite_eq_right zero]
      exact Map.mem_map.mpr ⟨0, List.mem_cons_self, rfl⟩
    exact nonnegative_of_root interval start velocity _ zero (crossing_eq start velocity 0 zero)
      (partition.cut_outside member present) middle parameter inside

/-- A retained zero cut and nonpositive midpoint certify the same affine coordinate on the whole closed cell.

Negating its actual scalar readings uses the same original crossing and the
same partition occurrence; no reflected cut list or partition is rebuilt.
-/
theorem coordinate_nonpositive {cuts : List Coordinate} (partition : AxisPartition 0 1 cuts)
    {interval : Interval} (member : interval ∈ partition.intervals) (start velocity : Coordinate)
    (included : ∀ parameter ∈ crossings start velocity [0], parameter ∈ cuts)
    (middle : start + ((interval.lower + interval.upper) / 2) * velocity ≤ 0)
    (parameter : Coordinate) (inside : interval.lower ≤ parameter ∧ parameter ≤ interval.upper) :
    start + parameter * velocity ≤ 0 := by
  if zero : velocity = 0 then
    have constant (time : Coordinate) : start + time * velocity = start := by rewrite [zero]; ring1
    rewrite [constant] at middle
    rewrite [constant]
    exact middle
  else
    have present : (0 - start) / velocity ∈ cuts := by
      apply included
      dsimp only [crossings]
      rewrite [ite_eq_right zero]
      exact Map.mem_map.mpr ⟨0, List.mem_cons_self, rfl⟩
    have reflected (time : Coordinate) : -start + time * (-velocity) = -(start + time * velocity) := by ring1
    have negativeNonzero : -velocity ≠ 0 := by
      intro equal
      have original := congrArg Neg.neg equal
      rewrite [show -(-velocity) = velocity by ring1, show -(0 : Coordinate) = 0 by ring1] at original
      exact zero original
    have root := (reflected ((0 - start) / velocity)).trans
      (congrArg Neg.neg (crossing_eq start velocity 0 zero))
    rewrite [show -(0 : Coordinate) = 0 by ring1] at root
    have middleReflected := Arithmetic.neg_le_neg_direct middle
    rewrite [show -(0 : Coordinate) = 0 by ring1, ← reflected] at middleReflected
    have bound := nonnegative_of_root interval (-start) (-velocity) _ negativeNonzero root
      (partition.cut_outside member present) middleReflected parameter inside
    rewrite [reflected] at bound
    have original := Arithmetic.neg_le_neg_direct bound
    rewrite [show -(-(start + parameter * velocity)) = start + parameter * velocity by ring1,
      show -(0 : Coordinate) = 0 by ring1] at original
    exact original

/-- A zero of a nontrivial original affine coordinate occurs in its actual computed zero-crossing list.

The nontriviality condition excludes a stationary zero coordinate. The
actual vanishing reading identifies the same rational root materialized
by the original crossing procedure.
-/
theorem mem_crossings_of_zero (start velocity : Coordinate) (active : start ≠ 0 ∨ velocity ≠ 0)
    (parameter : Coordinate) (vanished : start + parameter * velocity = 0) :
    parameter ∈ crossings start velocity [0] := by
  by_cases stationary : velocity = 0
  · have constant : start + parameter * velocity = start := by rewrite [stationary]; ring1
    have zero := constant.symm.trans vanished
    rcases active with nonzero | moving
    · exact (nonzero zero).elim
    · exact (moving stationary).elim
  · have original : parameter = (0 - start) / velocity := by
      apply mul_right_cancel_of_ne stationary
      rewrite [div_mul_cancel_of_ne _ _ stationary]
      calc
        parameter * velocity = (start + parameter * velocity) - start := by ring1
        _ = 0 - start := congrArg (fun value : Coordinate => value - start) vanished
    dsimp only [crossings]
    rewrite [ite_eq_right stationary]
    exact Map.mem_map.mpr ⟨0, List.mem_cons_self, original.symm⟩

/-- A nontrivial affine coordinate cannot vanish strictly inside one original zero-cut cell.

The actual original crossing list is included among the retained cuts. A
moving zero would therefore be an excluded interior cut, while the
stationary case retains the supplied nonzero original constant.
-/
theorem coordinate_ne_zero {cuts : List Coordinate} (partition : AxisPartition 0 1 cuts)
    {interval : Interval} (member : interval ∈ partition.intervals) (start velocity : Coordinate)
    (included : ∀ parameter ∈ crossings start velocity [0], parameter ∈ cuts)
    (active : start ≠ 0 ∨ velocity ≠ 0) (parameter : Coordinate)
    (inside : interval.lower < parameter ∧ parameter < interval.upper) :
    start + parameter * velocity ≠ 0 := by
  intro vanished
  have present := included parameter (mem_crossings_of_zero start velocity active parameter vanished)
  rcases partition.cut_outside member present with before | after
  · exact not_lt_of_ge before inside.1
  · exact not_lt_of_ge after inside.2

end Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts

end
