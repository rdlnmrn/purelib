module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path
import Purelib.Approximation.Rational.Budget.Dyadic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Joining original level-set paths at an exact retained sample seam -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path

open Purelib.Approximation.Rational.Budget (half_pow_antitone)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3}

/-- Reuse the first source path's entire clock on the first half of the joined path. -/
private def firstHalf (clock : Clock) (first : clock.val ≤ 1 / 2) : Clock :=
  ⟨2 * clock.val, Arithmetic.mul_nonneg_direct (by decide +kernel) clock.property.1,
    (Arithmetic.mul_le_mul_of_nonneg_left_direct first (by decide +kernel)).trans_eq (by decide +kernel)⟩

/-- Reuse the second source path's entire clock on the last half of the joined path. -/
private def lastHalf (clock : Clock) (last : ¬ clock.val ≤ 1 / 2) : Clock := by
  refine ⟨2 * clock.val - 1, ?_, ?_⟩
  · have above : (1 / 2 : Rational) ≤ clock.val := (Arithmetic.lt_of_not_ge_direct last).le
    exact Arithmetic.sub_nonneg_direct ((show (1 : Rational) = 2 * (1 / 2) by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct above (by decide +kernel)))
  · exact (Arithmetic.sub_le_sub_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct clock.property.2 (by decide +kernel)) 1).trans_eq
      (by decide +kernel)

/-- Read the actual source path indicated by the exact half-clock decision. -/
private def joinedPoint (first last : Path box equation) (clock : Clock) : PointApproximation box equation :=
  if left : clock.val ≤ 1 / 2 then first.point (firstHalf clock left) else last.point (lastHalf clock left)

/-- Scaling a rational clock difference by two scales its absolute value by the same positive factor. -/
private theorem halfGap (first last offset : Rational) :
    ratAbs ((2 * last - offset) - (2 * first - offset)) = 2 * ratAbs (last - first) := by
  rw [show (2 * last - offset) - (2 * first - offset) = 2 * (last - first) by ring1,
    abs_mul_direct, abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 2)]

/-- The two original half clocks are each within the doubled clock gap from their shared seam. -/
private theorem seamGaps (first last : Clock) (early : first.val ≤ 1 / 2) (late : ¬ last.val ≤ 1 / 2) :
    ratAbs (Clock.last.val - (firstHalf first early).val) ≤ 2 * ratAbs (last.val - first.val) ∧
      ratAbs ((lastHalf last late).val - Clock.first.val) ≤ 2 * ratAbs (last.val - first.val) := by
  have leftPay : 2 * first.val ≤ 1 := (firstHalf first early).property.2
  have rightPay : (1 : Rational) ≤ 2 * last.val :=
    (Arithmetic.le_of_sub_nonneg_direct (lastHalf last late).property.1)
  have clocks : first.val ≤ last.val := early.trans (Arithmetic.lt_of_not_ge_direct late).le
  have mainGap := abs_of_nonnegative (Arithmetic.sub_nonneg_direct clocks)
  constructor
  · change ratAbs (1 - 2 * first.val) ≤ 2 * ratAbs (last.val - first.val)
    rw [mainGap, abs_of_nonnegative (Arithmetic.sub_nonneg_direct leftPay)]
    exact (Arithmetic.sub_le_sub_right_direct rightPay (2 * first.val)).trans_eq (by ring1)
  · change ratAbs (2 * last.val - 1 - 0) ≤ 2 * ratAbs (last.val - first.val)
    rw [show 2 * last.val - 1 - 0 = 2 * last.val - 1 by ring1, mainGap,
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct rightPay)]
    exact (Arithmetic.sub_le_sub_left_direct leftPay (2 * last.val)).trans_eq (by ring1)

/-- Join two actual original level-set paths with the same synchronized endpoint samples.

Both halves keep their original point names and their original polynomial
root evaluations. The join combines the two supplied clock requests.
Across the seam, each half pays one half of the requested Cartesian gap.
-/
public def join (first last : Path box equation)
    (seam : ∀ depth axis, (first.point Clock.last).sample depth axis = (last.point Clock.first).sample depth axis) :
    Path box equation where
  point := joinedPoint first last
  control gap positive := by
    let half := gap / 2
    have halfPositive : 0 < half := Field.div_pos_direct positive (by decide +kernel)
    let left := first.control half halfPositive
    let right := last.control half halfPositive
    let clockDepth := max left.val.1 right.val.1
    let sampleDepth := max left.val.2 right.val.2
    have firstClock : (1 / 2 : Rational) ^ clockDepth ≤ (1 / 2 : Rational) ^ left.val.1 :=
      half_pow_antitone (Purelib.Data.Nat.Order.le_max_left _ _)
    have lastClock : (1 / 2 : Rational) ^ clockDepth ≤ (1 / 2 : Rational) ^ right.val.1 :=
      half_pow_antitone (Purelib.Data.Nat.Order.le_max_right _ _)
    have twice : 2 * ((1 / 2 : Rational) ^ (clockDepth + 1)) = (1 / 2 : Rational) ^ clockDepth := by
      rw [pow_succ]
      set width := (1 / 2 : Rational) ^ clockDepth
      calc
        _ = (2 * (1 / 2 : Rational)) * width := by ring1
        _ = width := by rw [show 2 * (1 / 2 : Rational) = 1 by decide +kernel, one_mul]
    refine ⟨(clockDepth + 1, sampleDepth), ?_⟩
    intro source target close depth enough axis
    change ratAbs (target.val - source.val) ≤ (1 / 2 : Rational) ^ (clockDepth + 1) at close
    have doubled : 2 * ratAbs (target.val - source.val) ≤ (1 / 2 : Rational) ^ clockDepth :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct close (by decide +kernel)).trans_eq twice
    have firstDepth : left.val.2 ≤ depth := (Purelib.Data.Nat.Order.le_max_left _ _).trans enough
    have lastDepth : right.val.2 ≤ depth := (Purelib.Data.Nat.Order.le_max_right _ _).trans enough
    have halfBound : half ≤ gap :=
      (show half = half + 0 by rw [add_zero]).trans_le
        ((Arithmetic.add_le_add_direct (Basic.le_refl _) halfPositive.le).trans_eq (Fraction.Field.two_halves gap))
    have across (early late : Clock) (before : early.val ≤ 1 / 2) (after : ¬ late.val ≤ 1 / 2)
        (paid : 2 * ratAbs (late.val - early.val) ≤ (1 / 2 : Rational) ^ clockDepth) :
        ratAbs ((last.point (lastHalf late after)).sample depth axis -
          (first.point (firstHalf early before)).sample depth axis) ≤ gap := by
      let middle := (first.point Clock.last).sample depth axis
      let firstSample := (first.point (firstHalf early before)).sample depth axis
      let lastSample := (last.point (lastHalf late after)).sample depth axis
      have gaps := seamGaps early late before after
      have starts : ratAbs (middle - firstSample) ≤ half :=
        left.property _ _ (gaps.1.trans (paid.trans firstClock)) depth firstDepth axis
      have finishes : ratAbs (lastSample - middle) ≤ half := by
        change ratAbs (lastSample - (first.point Clock.last).sample depth axis) ≤ half
        rw [seam depth axis]
        exact right.property _ _ (gaps.2.trans (paid.trans lastClock)) depth lastDepth axis
      change ratAbs (lastSample - firstSample) ≤ gap
      rw [show lastSample - firstSample = (lastSample - middle) + (middle - firstSample) by ring1]
      exact (abs_add_le_direct _ _).trans
        ((Arithmetic.add_le_add_direct finishes starts).trans_eq (Fraction.Field.two_halves gap))
    unfold joinedPoint
    by_cases sourceLeft : source.val ≤ 1 / 2
    · by_cases targetLeft : target.val ≤ 1 / 2
      · rw [dite_eq_left sourceLeft, dite_eq_left targetLeft]
        have scaled : ratAbs ((firstHalf target targetLeft).val - (firstHalf source sourceLeft).val) ≤
            (1 / 2 : Rational) ^ left.val.1 := by
          change ratAbs (2 * target.val - 2 * source.val) ≤ _
          have scale := halfGap source.val target.val 0
          rw [show 2 * target.val - 0 = 2 * target.val by ring1,
            show 2 * source.val - 0 = 2 * source.val by ring1] at scale
          exact scale.trans_le (doubled.trans firstClock)
        exact (left.property _ _ scaled depth firstDepth axis).trans halfBound
      · rw [dite_eq_left sourceLeft, dite_eq_right targetLeft]
        exact across source target sourceLeft targetLeft doubled
    · by_cases targetLeft : target.val ≤ 1 / 2
      · rw [dite_eq_right sourceLeft, dite_eq_left targetLeft, abs_sub_comm_direct]
        apply across target source targetLeft sourceLeft
        rw [abs_sub_comm_direct]
        exact doubled
      · rw [dite_eq_right sourceLeft, dite_eq_right targetLeft]
        have scaled : ratAbs ((lastHalf target targetLeft).val - (lastHalf source sourceLeft).val) ≤
            (1 / 2 : Rational) ^ right.val.1 := by
          change ratAbs ((2 * target.val - 1) - (2 * source.val - 1)) ≤ _
          rw [halfGap]
          exact doubled.trans lastClock
        exact (right.property _ _ scaled depth lastDepth axis).trans halfBound

/-- The joined path starts at the same original point as its first path. -/
public theorem join_first (first last : Path box equation)
    (seam : ∀ depth axis, (first.point Clock.last).sample depth axis = (last.point Clock.first).sample depth axis) :
    ((first.join last seam).point Clock.first) = first.point Clock.first := by
  change joinedPoint first last Clock.first = _
  have before : Clock.first.val ≤ 1 / 2 := by decide +kernel
  unfold joinedPoint
  rw [dite_eq_left before]
  apply congrArg first.point
  apply Subtype.ext
  change (2 : Rational) * 0 = 0
  decide +kernel

/-- The joined path ends at the same original point as its last path. -/
public theorem join_last (first last : Path box equation)
    (seam : ∀ depth axis, (first.point Clock.last).sample depth axis = (last.point Clock.first).sample depth axis) :
    ((first.join last seam).point Clock.last) = last.point Clock.last := by
  change joinedPoint first last Clock.last = _
  have after : ¬ Clock.last.val ≤ 1 / 2 := by decide +kernel
  unfold joinedPoint
  rw [dite_eq_right after]
  apply congrArg last.point
  apply Subtype.ext
  change (2 : Rational) * 1 - 1 = 1
  decide +kernel

end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path
