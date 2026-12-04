module

public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-!
# Exact non-affine reversing chart

The retained rational map, its expression bank, signed Jacobian and inverse
use the same original source and image boxes.
-/

public section

namespace Purelib.Examples.RationalFunctions.ReversingChart

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)

/-- Retain the original nonunit source box. -/
@[expose] def box : Box := ⟨0, 1, 0, 2, by decide, by decide⟩

/-- The actual common denominator belongs to the first original map coordinate. -/
@[expose] def denominator : Sparse Rational 2 := Sparse.add (Sparse.constant 1) (Sparse.atom 0)

/-- The genuine original rational map reverses orientation and changes its first coordinate nonlinearly. -/
@[expose] def map : RationalMap :=
  ⟨⟨Sparse.atom 0, denominator⟩, RationalFunction.neg (RationalFunction.coordinate 1)⟩

/-- Retain every original first, second and Jacobian expression once. -/
@[expose] def expressions := Expressions.ofMap map

/-- The original Gaussian point supplies the same original plane-coordinate environment. -/
@[expose] def environment (point : Canonical) (component : Fin 2) : Rational :=
  if component.val = 0 then point.re else point.im

/-- Both original map coordinates have their true whole-coordinate quotient readings. -/
theorem map_value (point : Point Rational) :
    map.eval point = ⟨point.x / (1 + point.x), -point.y⟩ := by
  apply Point.ext
  · change (Sparse.atom 0).eval (Point.environment point) /
      (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval (Point.environment point) = _
    rewrite [Sparse.eval_atom, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · change (RationalFunction.neg (RationalFunction.coordinate 1)).eval (Point.environment point) = _
    rewrite [eval_neg, eval_coordinate]
    rfl

/-- The actual original box gives a strictly positive uniform interval for the map denominator. -/
theorem linear_bounds (point : Canonical) (inside : box.Contains point) :
    1 ≤ 1 + point.re ∧ 1 + point.re ≤ 2 := by
  refine ⟨?_, ?_⟩
  · exact (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) inside.1)
  · exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) inside.2.1).trans_eq (by decide)

/-- Both original map coordinates are defined at every actual source box point. -/
theorem map_defined (point : Canonical) (inside : box.Contains point) :
    map.Defined ⟨point.re, point.im⟩ := by
  constructor
  · have positive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1
    change denominator.eval (environment point) ≠ 0
    rewrite [show denominator.eval (environment point) = 1 + point.re by
      dsimp only [denominator]; rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]; rfl]
    exact positive.ne'
  · exact RationalFunction.defined_neg _ _ (RationalFunction.defined_ofPolynomial _ _)

/-- The actual retained Jacobian first column reads the genuine nonlinear quotient derivative and zero. -/
theorem jacobian_first (point : Canonical) :
    ((expressions.first.get 0).get 0).eval (environment point) = 1 / (1 + point.re) ^ 2 ∧
      ((expressions.first.get 0).get 1).eval (environment point) = 0 := by
  constructor
  · have top : ((expressions.first.get 0).get 0).numerator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    have bottom : ((expressions.first.get 0).get 0).denominator.terms = (Sparse.pow denominator 2).terms := by decide
    change ((expressions.first.get 0).get 0).numerator.eval (environment point) /
      ((expressions.first.get 0).get 0).denominator.eval (environment point) = _
    rewrite [Sparse.eval_eq_of_terms_eq (environment point) top, Sparse.eval_constant,
      Sparse.eval_eq_of_terms_eq (environment point) bottom, Sparse.eval_pow]
    change 1 / (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval (environment point) ^ 2 = _
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · change ((RationalFunction.neg (RationalFunction.coordinate 1)).derivative 0).eval (environment point) = 0
    rewrite [derivative_eval_neg, derivative_eval_coordinate]
    decide

/-- The actual second Jacobian column retains zero and the genuine negative unit ordinate derivative. -/
theorem jacobian_second (point : Canonical) :
    ((expressions.first.get 1).get 0).eval (environment point) = 0 ∧
      ((expressions.first.get 1).get 1).eval (environment point) = -1 := by
  constructor
  · have top : ((expressions.first.get 1).get 0).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide
    change ((expressions.first.get 1).get 0).numerator.eval (environment point) /
      ((expressions.first.get 1).get 0).denominator.eval (environment point) = _
    rewrite [Sparse.eval_eq_of_terms_eq (environment point) top, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _
  · change ((RationalFunction.neg (RationalFunction.coordinate 1)).derivative 1).eval (environment point) = -1
    rewrite [derivative_eval_neg, derivative_eval_coordinate]
    decide

/-- The signed original determinant is negative with the actual retained nonlinear denominator. -/
theorem determinant_value (point : Canonical) (inside : box.Contains point) :
    expressions.determinant.eval (environment point) = -(1 / (1 + point.re) ^ 2) := by
  change expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) = _
  rewrite [expressions.determinant_eval ⟨point.re, point.im⟩ (map_defined point inside), expressions.jacobian_eq]
  change ((expressions.first.get 0).get 0).eval (environment point) *
      ((expressions.first.get 1).get 1).eval (environment point) -
    ((expressions.first.get 1).get 0).eval (environment point) *
      ((expressions.first.get 0).get 1).eval (environment point) = _
  rewrite [(jacobian_first point).1, (jacobian_first point).2,
    (jacobian_second point).1, (jacobian_second point).2]
  ring1

/-- The actual signed Jacobian is negative everywhere on the whole original box, hence is a genuine unit there. -/
theorem determinant_negative (point : Canonical) (inside : box.Contains point) :
    expressions.determinant.eval (environment point) < 0 := by
  have linearPositive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1
  have positive := Field.div_pos_direct (by decide : (0 : Rational) < 1)
    (Arithmetic.pow_pos_direct linearPositive 2)
  rewrite [determinant_value point inside]
  exact (Arithmetic.neg_lt_neg_direct positive).trans_eq (by ring1)

/-- The original target coordinate box retains the actual orientation-reversed image rectangle. -/
@[expose] def imageBox : Box := ⟨0, 1 / 2, -2, 0, by decide, by decide⟩

/-- Every actual source point maps into the true original image box. -/
theorem image_contains (point : Canonical) (inside : box.Contains point) :
    imageBox.Contains ⟨(map.eval ⟨point.re, point.im⟩).x, (map.eval ⟨point.re, point.im⟩).y⟩ := by
  rewrite [map_value]
  change 0 ≤ point.re / (1 + point.re) ∧ point.re / (1 + point.re) ≤ 1 / 2 ∧
    -2 ≤ -point.im ∧ -point.im ≤ 0
  have positive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1
  refine ⟨Field.div_nonneg_direct inside.1 positive.le, ?_,
    Arithmetic.neg_le_neg_direct inside.2.2.2, ?_⟩
  · apply (Field.div_le_iff_pos positive).mpr
    have upper : point.re ≤ (1 : Rational) := inside.2.1
    have half := Arithmetic.mul_le_mul_of_nonneg_left_direct upper
      (by decide : (0 : Rational) ≤ 1 / 2)
    calc
      _ = (1 : Rational) * point.re := by ring1
      _ = ((1 / 2 : Rational) + 1 / 2) * point.re :=
        congrArg (fun factor : Rational => factor * point.re) (by decide)
      _ = (1 / 2 : Rational) * point.re + (1 / 2) * point.re := by ring1
      _ ≤ (1 / 2 : Rational) * 1 + (1 / 2) * point.re :=
        Arithmetic.add_le_add_direct half (Basic.le_refl _)
      _ = _ := by ring1
  · have lower : (0 : Rational) ≤ point.im := inside.2.2.1
    exact (Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1)

/-- The actual inverse rational map retains its own numerator, denominator and original point owner. -/
@[expose] def inverse : RationalMap :=
  ⟨⟨Sparse.atom 0, Sparse.sub (Sparse.constant 1) (Sparse.atom 0)⟩,
    RationalFunction.neg (RationalFunction.coordinate 1)⟩

/-- The supplied inverse reads the genuine rational coordinate inverse, with no square root or choice. -/
private theorem inverse_value (point : Point Rational) :
    inverse.eval point = ⟨point.x / (1 - point.x), -point.y⟩ := by
  apply Point.ext
  · change (Sparse.atom 0).eval (Point.environment point) /
      (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)).eval (Point.environment point) = _
    rewrite [Sparse.eval_atom, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · change (RationalFunction.neg (RationalFunction.coordinate 1)).eval (Point.environment point) = _
    rewrite [eval_neg, eval_coordinate]
    rfl

/-- The actual inverse denominator has a positive uniform floor on the entire original image box. -/
private theorem inverse_floor (point : Canonical) (inside : imageBox.Contains point) :
    (1 / 2 : Rational) ≤ 1 - point.re :=
  (show (1 / 2 : Rational) = 1 - 1 / 2 by decide).trans_le
    (Arithmetic.sub_le_sub_left_direct inside.2.1 1)

/-- Both actual inverse-coordinate denominators are nonzero on the same original image box. -/
theorem inverse_defined (point : Canonical) (inside : imageBox.Contains point) :
    inverse.Defined ⟨point.re, point.im⟩ := by
  constructor
  · have positive := (by decide : (0 : Rational) < 1 / 2).trans_le (inverse_floor point inside)
    change (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)).eval (environment point) ≠ 0
    rewrite [Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom]
    exact positive.ne'
  · exact RationalFunction.defined_neg _ _ (RationalFunction.defined_ofPolynomial _ _)

/-- Every original image-box point has its actual inverse inside the same retained source box. -/
theorem inverse_contains (point : Canonical) (inside : imageBox.Contains point) :
    box.Contains ⟨(inverse.eval ⟨point.re, point.im⟩).x, (inverse.eval ⟨point.re, point.im⟩).y⟩ := by
  rewrite [inverse_value]
  change 0 ≤ point.re / (1 - point.re) ∧ point.re / (1 - point.re) ≤ 1 ∧
    0 ≤ -point.im ∧ -point.im ≤ 2
  have positive := (by decide : (0 : Rational) < 1 / 2).trans_le (inverse_floor point inside)
  refine ⟨Field.div_nonneg_direct inside.1 positive.le, ?_, ?_, ?_⟩
  · apply (Field.div_le_iff_pos positive).mpr
    have half := (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2.1
      (by decide : (0 : Rational) ≤ 2)).trans_eq (show (2 : Rational) * (1 / 2) = 1 by decide)
    have shifted := Arithmetic.sub_le_sub_right_direct half point.re
    exact (show point.re = 2 * point.re - point.re by ring1).trans_le
      (shifted.trans_eq (by ring1))
  · exact (show (0 : Rational) = -0 by ring1).trans_le (Arithmetic.neg_le_neg_direct inside.2.2.2)
  · have lower : (-2 : Rational) ≤ point.im := inside.2.2.1
    exact (Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1)

/-- Exact rational cancellation proves the actual coordinate inverse on the two genuine denominator domains. -/
private theorem inverse_ratio (value : Rational) (first : 1 - value ≠ 0)
    (second : 1 + value / (1 - value) ≠ 0) : (value / (1 - value)) / (1 + value / (1 - value)) = value := by
  apply Fraction.Field.mul_right_cancel_of_ne second
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ second]
  apply Fraction.Field.mul_right_cancel_of_ne first
  have cancel := Fraction.Field.div_mul_cancel_of_ne value (1 - value) first
  calc
    _ = value := cancel
    _ = value * (1 - value) + value * value := by ring1
    _ = value * (1 - value) + value * ((value / (1 - value)) * (1 - value)) := by
      rewrite [cancel]
      rfl
    _ = _ := by ring1

/-- The actual inverse followed by the actual map returns every original image point. -/
theorem inverse_image (point : Canonical) (inside : imageBox.Contains point) :
    map.eval (inverse.eval ⟨point.re, point.im⟩) = ⟨point.re, point.im⟩ := by
  have first := (by decide : (0 : Rational) < 1 / 2).trans_le (inverse_floor point inside)
  have sourceInside := inverse_contains point inside
  have positive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds _ sourceInside).1
  change 0 < 1 + (inverse.eval ⟨point.re, point.im⟩).x at positive
  rewrite [inverse_value] at positive
  rewrite [inverse_value, map_value]
  apply Point.ext
  · exact inverse_ratio point.re first.ne' positive.ne'
  · change -(-point.im) = point.im
    ring1

end Purelib.Examples.RationalFunctions.ReversingChart
