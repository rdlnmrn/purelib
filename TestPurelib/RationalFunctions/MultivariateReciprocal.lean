module

import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-!
# Original varying-denominator finite reciprocal models

The retained quotient (x+y)/(1+x) has a genuinely varying denominator on
the whole original unit box. Both original partial caches and one captured
polynomial model family are reused. Full-box derivative payments and an
exact nonzero partial residual exercise the finite algebra and schedule.
-/

namespace TestPurelib.RationalFunctions.MultivariateReciprocal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- The actual retained quotient has both varying numerator and varying denominator. -/
private def expression : RationalFunction 2 :=
  ⟨Sparse.add (Sparse.atom 0) (Sparse.atom 1), Sparse.add (Sparse.constant 1) (Sparse.atom 0)⟩

/-- The original coordinate environment reads the same original box point. -/
private def environment (point : Canonical) (direction : Fin 2) : Rational :=
  if direction.val = 0 then point.re else point.im

/-- Materialize both genuine original quotient derivative records before producing any models. -/
private def derivatives := vectorOfFn (fun direction : Fin 2 => expression.derivative direction)

/-- Each derivative occurrence reads its actual retained original record. -/
private theorem derivatives_eq (direction : Fin 2) : derivatives.get direction = expression.derivative direction :=
  vectorOfFn_apply _ direction

/-- Retain the actual original geometric parameter as data before producing models. -/
private def parameterCache := Reciprocal.parameter expression 4

/-- Retain the actual original scaled numerator as data before producing models. -/
private def numeratorCache := Reciprocal.scaledNumerator expression 4

/-- Produce each model from the same two actual stored original coefficient caches. -/
private def family (depth : Nat) :=
  Reciprocal.model expression 4 parameterCache rfl numeratorCache rfl depth

/-- Every stage adopts those same original two coefficient-cache equations. -/
private theorem family_eq (depth : Nat) : family depth = Reciprocal.model expression 4
    (Reciprocal.parameter expression 4) rfl (Reciprocal.scaledNumerator expression 4) rfl depth := rfl

/-- Compute the original contraction block once before reading a stage. -/
private def block := Geometric.Contraction.block 1 4

/-- The actual doubled finite schedule retains that same original block. -/
private def depth (stage : Nat) := block * (2 * stage + 2)

/-- The original numerator reads both actual coordinates. -/
private theorem numerator_value (point : Canonical) :
    expression.numerator.eval (environment point) = point.re + point.im := by
  change (Sparse.add (Sparse.atom 0) (Sparse.atom 1)).eval (environment point) = _
  rewrite [Sparse.eval_add, Sparse.eval_atom, Sparse.eval_atom]
  rfl

/-- The original denominator reads one plus the actual first coordinate. -/
private theorem denominator_value (point : Canonical) :
    expression.denominator.eval (environment point) = 1 + point.re := by
  change (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval (environment point) = _
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The coordinate polynomial has the same genuine original partial as its quotient embedding. -/
private theorem atom_partial (point : Canonical) (axis direction : Fin 2) :
    ((Sparse.atom axis : Sparse Rational 2).derivative direction).eval (environment point) =
      if axis = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction (environment point) (Sparse.atom axis)).symm.trans
    (RationalFunction.derivative_eval_coordinate (environment point) axis direction)

/-- Both actual original numerator partials read one. -/
private theorem numerator_partial (point : Canonical) (direction : Fin 2) :
    (expression.numerator.derivative direction).eval (environment point) = 1 := by
  change ((Sparse.add (Sparse.atom 0) (Sparse.atom 1)).derivative direction).eval (environment point) = _
  rewrite [Sparse.eval_partial_add, atom_partial, atom_partial]
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> decide

/-- The first actual denominator partial is nonzero and the second is zero. -/
private theorem denominator_partial (point : Canonical) (direction : Fin 2) :
    (expression.denominator.derivative direction).eval (environment point) = if direction = 0 then 1 else 0 := by
  change ((Sparse.add (Sparse.constant 1) (Sparse.atom 0)).derivative direction).eval (environment point) = _
  rewrite [Sparse.eval_partial_add, Sparse.eval_partial_constant, atom_partial]
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl <;> decide

/-- Genuine whole-box inequalities certify the original squared denominator and numerator bounds. -/
private theorem box_bounds (point : Canonical) (inside : Box.unit.Contains point) :
    1 ≤ expression.denominator.eval (environment point) ^ 2 ∧
      expression.denominator.eval (environment point) ^ 2 ≤ 4 ∧
        expression.numerator.eval (environment point) ^ 2 ≤ 4 := by
  have denominatorLower : (1 : Rational) ≤ 1 + point.re :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) inside.1).trans_eq (by ring1)
  have denominatorUpper : 1 + point.re ≤ (2 : Rational) :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) inside.2.1).trans_eq (by decide)
  have numeratorLower : (0 : Rational) ≤ point.re + point.im :=
    (Arithmetic.add_le_add_direct inside.1 inside.2.2.1).trans_eq (by ring1)
  have numeratorUpper : point.re + point.im ≤ (2 : Rational) :=
    (Arithmetic.add_le_add_direct inside.2.1 inside.2.2.2).trans_eq (by decide)
  rewrite [denominator_value, numerator_value]
  refine ⟨?_, ?_, ?_⟩
  · exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) denominatorLower 2)
  · exact (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans denominatorLower)
      denominatorUpper 2).trans_eq (by decide)
  · exact (Arithmetic.pow_le_pow_direct numeratorLower numeratorUpper 2).trans_eq (by decide)

/-- The actual quotient stays in its original denominator domain throughout the entire original box. -/
example (point : Canonical) (inside : Box.unit.Contains point) : expression.Defined (environment point) :=
  RationalFunction.defined_of_square_lower expression (environment point) 1 (by decide) (box_bounds point inside).1

/-- Every actual retained value model receives the derived whole-box scale-four squared payment. -/
theorem value_error (stage : Nat) (point : Canonical) (inside : Box.unit.Contains point) :
    (expression.eval (environment point) - (family (depth stage)).eval (environment point)) ^ 2 ≤
      quarterRadius 4 stage := by
  rewrite [family_eq]
  exact Reciprocal.value_error_le rfl rfl (environment point) 1 4 (by decide)
    (box_bounds point inside).1 (box_bounds point inside).2.1 (box_bounds point inside).2.2 stage

/-- The genuine varying-denominator first partial has its derived full-box squared residual payment. -/
theorem first_partial_error (stage : Nat) (point : Canonical) (inside : Box.unit.Contains point) :
    ((derivatives.get 0).eval (environment point) -
      ((family (depth stage)).derivative 0).eval (environment point)) ^ 2 ≤ quarterRadius 1184 stage := by
  rewrite [family_eq]
  have paid := Reciprocal.partial_error_le rfl rfl (environment point) 0 (derivatives.get 0) (derivatives_eq 0)
    1 4 1 1 (by decide) (box_bounds point inside).1 (box_bounds point inside).2.1
    (box_bounds point inside).2.2 (by rewrite [numerator_partial]; decide)
    (by rewrite [denominator_partial]; decide) stage
  have scale : 2 * (2 * ((1 : Rational) * 4 + 4 * 1) / 1 ^ 2 +
      (4 / 1) * (9 * (Geometric.Contraction.block 1 4 : Rational) ^ 2) * (4 * 1 / 4)) = 1184 := by
    have retained : Geometric.Contraction.block 1 4 = 4 := by decide
    have literal : (1184 : Rational) = Fraction.Cast.fromInt 1184 := by
      simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 1184
    rewrite [retained, literal]
    decide
  rewrite [scale] at paid
  exact paid

/-- The second actual partial receives its independently derived scale-sixteen payment. -/
theorem second_partial_error (stage : Nat) (point : Canonical) (inside : Box.unit.Contains point) :
    ((derivatives.get 1).eval (environment point) -
      ((family (depth stage)).derivative 1).eval (environment point)) ^ 2 ≤ quarterRadius 16 stage := by
  rewrite [family_eq]
  have paid := Reciprocal.partial_error_le rfl rfl (environment point) 1 (derivatives.get 1) (derivatives_eq 1)
    1 4 1 0 (by decide) (box_bounds point inside).1 (box_bounds point inside).2.1
    (box_bounds point inside).2.2 (by rewrite [numerator_partial]; decide)
    (by rewrite [denominator_partial]; decide) stage
  have scale : 2 * (2 * ((1 : Rational) * 4 + 4 * 0) / 1 ^ 2 +
      (4 / 1) * (9 * (Geometric.Contraction.block 1 4 : Rational) ^ 2) * (4 * 0 / 4)) = 16 := by decide
  rewrite [scale] at paid
  exact paid

/-- The actual lowest model has a nonzero first-partial residual at the genuine interior midpoint. -/
theorem midpoint_partial_residual :
    (derivatives.get 0).eval (environment ⟨1 / 2, 1 / 2⟩) -
      ((family 0).derivative 0).eval (environment ⟨1 / 2, 1 / 2⟩) = -29 / 72 := by
  rewrite [family_eq]
  have actual := Reciprocal.partial_remainder (input := expression) (upper := 4) rfl rfl 0 (environment ⟨1 / 2, 1 / 2⟩)
    (show expression.Defined (environment ⟨1 / 2, 1 / 2⟩) by decide) 0
    (derivatives.get 0) (derivatives_eq 0)
  rewrite [actual]
  have first : (derivatives.get 0).eval (environment ⟨1 / 2, 1 / 2⟩) = 2 / 9 := by decide
  have value : expression.eval (environment ⟨1 / 2, 1 / 2⟩) = 2 / 3 := by decide
  rewrite [first, value, Reciprocal.parameter_eval, Reciprocal.parameter_partial,
    denominator_value, denominator_partial]
  change (2 / 9 : Rational) * (1 - ((1 + 1 / 2) ^ 2) * (4 : Rational)⁻¹) ^ (0 + 1) +
    (2 / 3) * ((0 + 1 : Nat) : Rational) * (1 - ((1 + 1 / 2) ^ 2) * (4 : Rational)⁻¹) ^ 0 *
      -(2 * (1 + 1 / 2) * 1 * (4 : Rational)⁻¹) = -29 / 72
  have numeratorLiteral : (29 : Rational) = Fraction.Cast.fromInt 29 := by
    simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 29
  have denominatorLiteral : (72 : Rational) = Fraction.Cast.fromInt 72 := by
    simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 72
  rewrite [numeratorLiteral, denominatorLiteral]
  decide

end TestPurelib.RationalFunctions.MultivariateReciprocal
