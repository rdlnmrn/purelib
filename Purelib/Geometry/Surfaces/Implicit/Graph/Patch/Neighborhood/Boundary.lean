module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood
public import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # A computable wall clearance for the same outer polynomial box -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.NeighborhoodScale

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_add_le_direct abs_of_nonnegative abs_neg_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {outer : Box}

/-- Add one to the largest original secant magnitude to obtain a positive denominator. -/
private def boundaryScale (saved : SecantRanges equation outer) : Rational :=
  1 + maximum (fun axis => (saved axis).range.magnitude)

/-- The original finite coordinate secant denominator is positive. -/
private theorem boundaryScale_pos (saved : SecantRanges equation outer) :
    0 < boundaryScale saved := by
  have nonnegative : 0 ≤ maximum (fun axis => (saved axis).range.magnitude) :=
    ((saved 0).range.magnitude_nonneg).trans (le_maximum _ 0)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) nonnegative

/-- Every original axial displacement uses a coefficient no larger than the wall denominator. -/
private theorem magnitude_le_boundaryScale (saved : SecantRanges equation outer) (axis : Fin 3) :
    (saved axis).range.magnitude ≤ boundaryScale saved := by
  let bound := maximum (fun coordinate => (saved coordinate).range.magnitude)
  have bumped := Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1)
    (show bound ≤ bound from le_rfl)
  rw [zero_add] at bumped
  exact (le_maximum _ axis).trans bumped

/-- Compute the common neighborhood scale from a positive outer boundary margin and a derivative margin. -/
public def ofBoundary (saved : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative) :
    NeighborhoodScale equation outer :=
  ⟨boundary / 2 / boundaryScale saved, derivative,
    Field.div_pos_direct (Field.div_pos_direct boundaryPositive (by decide +kernel)) (boundaryScale_pos saved),
    derivativePositive⟩

/-- The common scale retains the supplied original derivative margin exactly. -/
public theorem ofBoundary_derivative (saved : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative) :
    (ofBoundary saved boundaryPositive derivativePositive).derivative = derivative := (rfl)

/-- A finite reading below half the boundary margin has certified room at every outer wall.

The original secant along the axis to each wall pays the same value
difference. The resulting clearance is uniform over all in-box readings
with the stated residual bound.
-/
public theorem hasRoom_of_boundary (saved : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative)
    (excluded : ∀ axis upper point, (outer.face axis upper).Contains point →
      boundary ≤ Fraction.abs (equation.eval point))
    {point : Fin 3 → Rational} (inside : outer.Contains point)
    (small : Fraction.abs (equation.eval point) ≤ boundary / 2) :
    (ofBoundary saved boundaryPositive derivativePositive).HasRoom point := by
  have wall (axis : Fin 3) (upper : Bool) :
      boundary / 2 / boundaryScale saved ≤ Fraction.abs (outer.endpoint axis upper - point axis) := by
    let fiber : Fiber outer := ⟨axis, point, fun coordinate _ => inside coordinate⟩
    let wallPoint := fiber.point (outer.endpoint axis upper)
    have onWall : (outer.face axis upper).Contains wallPoint :=
      (outer.face_contains_iff axis upper _).mpr
        ⟨fiber.point_inside (outer.endpoint_contains axis upper), fiber.point_direction _⟩
    have original : equation.eval (fiber.point (point axis)) = equation.eval point := by
      apply equation.eval_congr
      intro coordinate
      by_cases same : coordinate = axis
      · subst coordinate
        exact fiber.point_direction _
      · exact fiber.point_transverse _ _ same
    obtain ⟨slope, range, factored⟩ := (saved axis).factor (fiber := fiber)
      (inside axis) (outer.endpoint_contains axis upper)
    rw [original] at factored
    let first := equation.eval point
    let last := equation.eval wallPoint
    let gap := Fraction.abs (outer.endpoint axis upper - point axis)
    have viaWall : boundary / 2 ≤ Fraction.abs (last - first) := by
      have addition := abs_add_le_direct (last - first) first
      rw [show last - first + first = last by ring1] at addition
      have reverse := Arithmetic.sub_le_sub_right_direct addition (Fraction.abs first)
      have paid := Arithmetic.sub_le_sub_direct (excluded axis upper wallPoint onWall) small
      have doubled : boundary / 2 + boundary / 2 = boundary := by
        exact (show boundary / 2 + boundary / 2 = (boundary / 2) * 2 by ring1).trans
          (Fraction.Field.div_mul_cancel_of_ne boundary 2 (by decide +kernel))
      calc
        _ = boundary - boundary / 2 :=
          (show boundary / 2 = (boundary / 2 + boundary / 2) - boundary / 2 by ring1).trans
            (congrArg (fun value => value - boundary / 2) doubled)
        _ ≤ Fraction.abs last - Fraction.abs first := paid
        _ ≤ _ := reverse.trans_eq (by ring1)
    apply (Field.div_le_iff_pos (boundaryScale_pos saved)).mpr
    change last - first = (outer.endpoint axis upper - point axis) * slope at factored
    rw [factored, abs_mul_direct] at viaWall
    exact (viaWall.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (((saved axis).range.abs_le_magnitude range).trans (magnitude_le_boundaryScale saved axis))
      (Arithmetic.abs_nonneg_direct _))).trans_eq (by ring1)
  intro axis
  constructor
  · have paid := wall axis false
    rw [outer.endpoint_lower, show (outer.axis axis).lower - point axis =
      -(point axis - (outer.axis axis).lower) by ring1, abs_neg_direct,
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct (inside axis).1)] at paid
    exact paid
  · have paid := wall axis true
    rw [outer.endpoint_upper, abs_of_nonnegative (Arithmetic.sub_nonneg_direct (inside axis).2)] at paid
    exact paid

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.NeighborhoodScale
