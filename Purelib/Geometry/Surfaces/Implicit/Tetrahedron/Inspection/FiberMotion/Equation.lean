module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse.Modulus
import Purelib.Data.Rat.Interval.SplitTransport.Variation
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
-- The residual is read from the original midpoint and its actual signed bracket.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion
import Purelib.Data.Rat.Bounds.Abs
-- Read the original affine interpolation defining the reversed spatial sample.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The original equation at the finite ambient motion of an affine zero -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {inspection : Inspection equation box index} {point : Barycentric}

/-- The original polynomial residual at each retained midpoint is paid by the actual clock width.

Both original signed bracket endpoints are retained. Compare the
midpoint with its lower endpoint to pay the positive part and with its
upper endpoint to pay the negative part.
-/
public theorem rootClock_residual_le (saved : inspection.CrossingAt point) (depth : Nat) :
    Fraction.abs (saved.fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)
      (saved.rootClock depth)) ≤ (1 / 2 : Rational) ^ depth * saved.attempt.slopeMagnitude := by
  let bracket := Bracket.latest ((saved.admitted.faceSigns.crossing point saved.mixed).refine depth)
  let range := saved.rootInterval depth
  let mid := saved.rootClock depth
  let read := saved.fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)
  have lower : read range.lower ≤ 0 := bracket.lower_eq.symm.trans_le bracket.below
  have upper : 0 ≤ read range.upper := bracket.above.trans_eq bracket.upper_eq
  have midway : range.Contains mid := ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have unit := saved.rootInterval_refines (Nat.zero_le depth)
  rw [saved.rootInterval_zero] at unit
  have lo : 0 ≤ range.lower ∧ range.lower ≤ 1 := ⟨unit.1, range.valid.trans unit.2⟩
  have hi : 0 ≤ range.upper ∧ range.upper ≤ 1 := ⟨unit.1.trans range.valid, unit.2⟩
  have middle := saved.rootClock_inside depth
  have first := saved.attempt.restrict_abs_sub_le saved.fiber lo ⟨middle.1.le, middle.2.le⟩
  have last := saved.attempt.restrict_abs_sub_le saved.fiber ⟨middle.1.le, middle.2.le⟩ hi
  have firstDist : Fraction.abs (mid - range.lower) ≤ range.width := by
    rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct midway.1)]
    exact Arithmetic.sub_le_sub_right_direct midway.2 range.lower
  have lastDist : Fraction.abs (range.upper - mid) ≤ range.width := by
    rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct midway.2)]
    exact Arithmetic.sub_le_sub_left_direct midway.1 range.upper
  rw [← saved.rootInterval_width depth]
  apply Basic.max_le
  · calc
      read mid = read mid - 0 := by ring1
      _ ≤ read mid - read range.lower := Arithmetic.sub_le_sub_left_direct lower _
      _ ≤ Fraction.abs (read mid - read range.lower) := Basic.le_max_left _ _
      _ ≤ _ := first.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct firstDist
        saved.attempt.slopeMagnitude_nonnegative)
  · calc
      -read mid = 0 - read mid := by ring1
      _ ≤ read range.upper - read mid := Arithmetic.sub_le_sub_right_direct upper _
      _ ≤ Fraction.abs (read range.upper - read mid) := Basic.le_max_left _ _
      _ ≤ _ := last.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct lastDist
        saved.attempt.slopeMagnitude_nonnegative)

/-- Moving an exact original affine zero pays the original polynomial residual at the same finite image. -/
public theorem move_residual_le (saved : inspection.CrossingAt point)
    (zero : point.affine inspection.readings.value = 0) (depth : Nat) :
    Fraction.abs (spatialEval equation ((saved.move depth).position (box.tetrahedronVertices index))) ≤
      (1 / 2 : Rational) ^ depth * saved.attempt.slopeMagnitude := by
  let vertices := box.tetrahedronVertices index
  have moved : saved.movedClock depth saved.time = saved.rootClock depth :=
    (congrArg (saved.movedClock depth) (saved.time_eq_affine_of_zero zero)).trans (saved.movedClock_affine depth)
  have value := saved.fiber.restrict_atTime vertices (spatialEval equation)
    (saved.movedClock depth saved.time) (saved.movedClock_inside depth).1.le
    (saved.movedClock_inside depth).2.le
  change saved.fiber.restrict vertices (spatialEval equation) (saved.movedClock depth saved.time) =
    spatialEval equation ((saved.move depth).position vertices) at value
  exact (congrArg Fraction.abs (value.symm.trans (congrArg _ moved))).trans_le
    (saved.rootClock_residual_le depth)

/-- A finite observation's residual pays the distance of its original clock to the retained midpoint. -/
public theorem rootClock_near_time (saved : inspection.CrossingAt point) {residual : Rational}
    (small : Fraction.abs (spatialEval equation (point.position (box.tetrahedronVertices index))) ≤ residual)
    (depth : Nat) :
    Fraction.abs (saved.time - saved.rootClock depth) ≤
      (1 / 2 : Rational) ^ depth + residual / saved.attempt.clockFloor := by
  let range := saved.rootInterval depth
  let clock := saved.time
  let midpoint := saved.rootClock depth
  let pad := residual / saved.attempt.clockFloor
  have padded : range.lower - pad ≤ clock ∧ clock ≤ range.upper + pad :=
    saved.admitted.crossingNear_point point saved.mixed residual small depth
  have lower : range.lower ≤ midpoint := lower_le_midpoint range
  have upper : midpoint ≤ range.upper := midpoint_le_upper range
  rw [← saved.rootInterval_width depth]
  change max (clock - midpoint) (-(clock - midpoint)) ≤ range.upper - range.lower + pad
  apply Basic.max_le
  · exact (Arithmetic.sub_le_sub_direct padded.2 lower).trans_eq (by ring1)
  · rw [show -(clock - midpoint) = midpoint - clock by ring1]
    exact (Arithmetic.sub_le_sub_direct upper padded.1).trans_eq (by ring1)

/-- At a small residual the inverse clock approaches the affine section at the paid spatial and dyadic rate. -/
public theorem unmovedClock_nearAffine_of_residual (saved : inspection.CrossingAt point) {residual : Rational}
    (small : Fraction.abs (spatialEval equation (point.position (box.tetrahedronVertices index))) ≤ residual)
    (depth : Nat) : Fraction.abs (saved.unmovedClock depth saved.time - saved.affineClock) ≤
      ((1 / 2 : Rational) ^ depth + residual / saved.attempt.clockFloor) / saved.rootMargin := by
  have positive := saved.rootMargin_pos
  have pay := saved.rootMargin_bounds depth
  have affine := saved.affineClock_inside
  have lower := Interval.SplitTransport.abs_gap_lower (x := saved.unmovedClock depth saved.time)
    (y := saved.affineClock) affine.1 affine.2 positive.le pay.1 pay.2
  change Fraction.abs (saved.unmovedClock depth saved.time - saved.affineClock) * saved.rootMargin ≤
    Fraction.abs (saved.movedClock depth (saved.unmovedClock depth saved.time) -
      saved.movedClock depth saved.affineClock) at lower
  rw [saved.movedClock_unmovedClock depth saved.time, saved.movedClock_affine depth] at lower
  exact (Field.le_div_iff_pos positive).mpr (lower.trans (saved.rootClock_near_time small depth))

/-- At an exact original polynomial zero the inverse clock approaches the affine section at the paid dyadic rate. -/
public theorem unmovedClock_nearAffine (saved : inspection.CrossingAt point)
    (zero : spatialEval equation (point.position (box.tetrahedronVertices index)) = 0) (depth : Nat) :
    Fraction.abs (saved.unmovedClock depth saved.time - saved.affineClock) ≤
      (1 / 2 : Rational) ^ depth / saved.rootMargin := by
  have small : Fraction.abs (spatialEval equation (point.position (box.tetrahedronVertices index))) ≤ 0 := by
    rw [zero]
    decide +kernel
  have paid := saved.unmovedClock_nearAffine_of_residual small depth
  rw [show (0 : Rational) / saved.attempt.clockFloor = 0 from Fraction.Field.zero_div_direct _,
    add_zero] at paid
  exact paid

/-- The actual inverse sample's affine residual decays on its original fiber.

The same two interpolant readings determine the affine slope. Their
absolute difference converts the paid inverse clock error to a value error.
-/
public theorem unmove_affine_residual_le (saved : inspection.CrossingAt point)
    (zero : spatialEval equation (point.position (box.tetrahedronVertices index)) = 0) (depth : Nat) :
    let values := inspection.readings.value
    Fraction.abs ((saved.unmove depth).affine values) ≤
      ((1 / 2 : Rational) ^ depth / saved.rootMargin) *
        Fraction.abs (saved.fiber.last.affine values - saved.fiber.first.affine values) := by
  let values := inspection.readings.value
  let first := saved.fiber.first.affine values
  let last := saved.fiber.last.affine values
  let time := saved.unmovedClock depth saved.time
  let affine := saved.affineClock
  have negative : first < 0 := by
    change saved.fiber.first.affine values < 0
    rw [readings_eq]
    exact saved.admitted.faceSigns.affine_negative saved.fiber
  have positive : 0 < last := by
    change 0 < saved.fiber.last.affine values
    rw [readings_eq]
    exact saved.admitted.faceSigns.affine_positive_last saved.fiber
  have vanishes := saved.fiber.affineZero_eval values negative positive
  dsimp only at vanishes
  rw [saved.fiber.atTime_affine] at vanishes
  change (1 - affine) * first + affine * last = 0 at vanishes
  have actual : (saved.unmove depth).affine values = (1 - time) * first + time * last :=
    saved.fiber.atTime_affine time (saved.unmovedClock_inside depth).1.le
      (saved.unmovedClock_inside depth).2.le values
  change Fraction.abs ((saved.unmove depth).affine values) ≤ _
  rw [actual, show (1 - time) * first + time * last = (time - affine) * (last - first) by
    calc
      _ = (time - affine) * (last - first) + ((1 - affine) * first + affine * last) := by ring1
      _ = _ := by rw [vanishes]; ring1, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (saved.unmovedClock_nearAffine zero depth)
    (Arithmetic.abs_nonneg_direct _)

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.Inspection.CrossingAt
