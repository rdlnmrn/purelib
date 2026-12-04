module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
public import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Geometry.Plane.Quadrant
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Uniform positive-parameter bounds on the original diamond

Each side remains the original affine curve between adjacent quadrant axes.
The retained quadratic parameter gives a root-free positive denominator
floor and ceiling on every original closed unit interval.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Compute the positive-parameter diamond's actual uniform denominator floor. -/
@[expose] def lower (parameter : Rational) : Rational := min 1 parameter / 2

/-- Compute the same original parameter's uniform denominator ceiling. -/
@[expose] def upper (parameter : Rational) : Rational := 1 + parameter

/-- The original positive parameter makes its same retained denominator floor strictly positive. -/
theorem lower_pos (parameter : Rational) (positive : 0 < parameter) : 0 < lower parameter :=
  Field.div_pos_direct (Basic.lt_min (by decide) positive) (by decide)

/-- The same original positive parameter gives a strictly positive denominator ceiling. -/
theorem upper_pos (parameter : Rational) (positive : 0 < parameter) : 0 < upper parameter :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) positive.le

/-- The squared coordinate radius of each original side is the same original affine unit-side expression. -/
theorem side_squares (index : Quadrant) (time : Rational) :
    ((diamondSide index).point time).re ^ 2 + ((diamondSide index).point time).im ^ 2 =
      (1 - time) ^ 2 + time ^ 2 := by
  have actual := Quadrant.unrotate_radius index
    (⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩ : Point Rational)
  rewrite [diamondSide_local] at actual
  exact (show ((diamondSide index).point time).re ^ 2 + ((diamondSide index).point time).im ^ 2 =
    ((diamondSide index).point time).re * ((diamondSide index).point time).re +
      ((diamondSide index).point time).im * ((diamondSide index).point time).im by ring1).trans
    (actual.symm.trans (by ring1))

/-- Every original affine unit side has the same rational half-unit squared-radius floor. -/
private theorem squares_lower (time : Rational) : (1 / 2 : Rational) ≤ (1 - time) ^ 2 + time ^ 2 := by
  apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
  apply Arithmetic.le_of_sub_nonneg_direct
  exact (Arithmetic.sq_nonneg_direct (1 - 2 * time)).trans_eq (by ring1)

/-- The original closed unit parameter bounds its same affine side's squared radius by one. -/
private theorem squares_upper (time : Rational) (start : 0 ≤ time) (stop : time ≤ 1) :
    (1 - time) ^ 2 + time ^ 2 ≤ 1 := by
  apply Arithmetic.le_of_sub_nonneg_direct
  exact (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.mul_nonneg_direct start (Arithmetic.sub_nonneg_direct stop))).trans_eq (by ring1)

/-- The original side norm has genuine uniform bounds in the same retained positive quadratic parameter. -/
theorem side_norm_bounds (parameter : Rational) (positive : 0 < parameter) (index : Quadrant)
    (time : Rational) (start : 0 ≤ time) (stop : time ≤ 1) :
    lower parameter ≤ (⟨((diamondSide index).point time).re,
        ((diamondSide index).point time).im⟩ : Pair Rational parameter).norm ∧
      (⟨((diamondSide index).point time).re,
        ((diamondSide index).point time).im⟩ : Pair Rational parameter).norm ≤ upper parameter := by
  let x := ((diamondSide index).point time).re
  let y := ((diamondSide index).point time).im
  have radius := side_squares index time
  change x ^ 2 + y ^ 2 = (1 - time) ^ 2 + time ^ 2 at radius
  have minimum := (Basic.lt_min (by decide : (0 : Rational) < 1) positive).le
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_left (1 : Rational) parameter)
    (Arithmetic.sq_nonneg_direct x)
  have second := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_right (1 : Rational) parameter)
    (Arithmetic.sq_nonneg_direct y)
  have metric := Arithmetic.add_le_add_direct first second
  have floor := Arithmetic.mul_le_mul_of_nonneg_left_direct (squares_lower time) minimum
  have radiusUpper := radius.trans_le (squares_upper time start stop)
  have xBound : x ^ 2 ≤ 1 :=
    ((show x ^ 2 = x ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct y))).trans radiusUpper
  have yBound : y ^ 2 ≤ 1 :=
    ((show y ^ 2 = 0 + y ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct x) (Basic.le_refl _))).trans radiusUpper
  constructor
  · change min 1 parameter / 2 ≤ x * x + parameter * y * y
    calc
      _ = min 1 parameter * (1 / 2 : Rational) :=
        (Fraction.Field.div_eq_mul_inv_direct _ _).trans
          (congrArg (fun value : Rational => min 1 parameter * value) (by decide))
      _ ≤ min 1 parameter * ((1 - time) ^ 2 + time ^ 2) := floor
      _ = min 1 parameter * (x ^ 2 + y ^ 2) := by rewrite [radius]; rfl
      _ = min 1 parameter * x ^ 2 + min 1 parameter * y ^ 2 := by ring1
      _ ≤ 1 * x ^ 2 + parameter * y ^ 2 := metric
      _ = _ := by ring1
  · change x * x + parameter * y * y ≤ 1 + parameter
    exact (show x * x + parameter * y * y = x ^ 2 + parameter * y ^ 2 by ring1).trans_le
      ((Arithmetic.add_le_add_direct xBound
        (Arithmetic.mul_le_mul_of_nonneg_left_direct yBound positive.le)).trans_eq (by ring1))

/-- Construct the actual original scalar coefficient table on one whole canonical side in its retained parameter. -/
@[expose] def expression (parameter : Rational) (index : Quadrant) :
    RationalPolynomial :=
  turningExpression (⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩ : Canonical)
    ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ parameter 0 1

/-- Every original adjacent-axis pair has coordinate determinant one. -/
theorem axes_determinant : ∀ index : Quadrant,
    (Quadrant.axis index).x * (Quadrant.axis (Quadrant.next index)).y -
      (Quadrant.axis index).y * (Quadrant.axis (Quadrant.next index)).x = 1 := by decide

/-- The actual whole-side scalar expression retains its original constant-one numerator. -/
theorem expression_numerator (parameter : Rational) (index : Quadrant) :
    (expression parameter index).numerator = Basic.constant 1 := by
  dsimp only [expression]
  rewrite [turningExpression_numerator, axes_determinant]
  exact congrArg Basic.constant (by ring1)

/-- The same original scalar denominator reads the supplied original side preparation's parameter norm. -/
theorem expression_norm (parameter : Rational) (index : Quadrant)
    (prepared : Prepared (diamondSide index) 0 1) (time : Rational) :
    Evaluation.scalarEval time (expression parameter index).denominator = (prepared.position parameter time).norm := by
  have actual := turningExpression_norm (diamondSide index)
    (⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩ : Canonical)
    ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ rfl
    prepared parameter (expression parameter index) rfl time
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
  exact actual

/-- Genuine original side geometry certifies the same scalar table on its entire original unit cell. -/
theorem expression_bounds (parameter : Rational) (positive : 0 < parameter) (index : Quadrant)
    (prepared : Prepared (diamondSide index) 0 1) :
    RefinementProgram.RationalBounds (expression parameter index) (lower parameter) (upper parameter) 1 := by
  refine ⟨lower_pos parameter positive, by decide, ?_⟩
  intro time start stop
  rewrite [expression_norm parameter index prepared time]
  have actual := side_norm_bounds parameter positive index time start stop
  refine ⟨actual.1, actual.2, ?_⟩
  rewrite [expression_numerator, Evaluation.scalarEval_constant]
  decide

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
