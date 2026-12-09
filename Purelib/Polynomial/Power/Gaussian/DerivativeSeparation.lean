module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Power.Residual.Bounds

import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Power.Order

import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Polynomial.Geometry.ClearPath
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Tactic.Ring

open Purelib.Data

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.Polynomial.Power.Gaussian.DerivativeSeparation
open Purelib.Algebra.Polynomial.DensePolynomial
open Purelib.Data.Gaussian

/-- A paid power-equation residual gives a uniform positive derivative quadrance.

The actual radicand has the displayed positive quadrance lower bound.
Paying one quarter of that bound controls the predecessor power and hence
the derivative at the actual finite reading, for every positive degree.
-/
theorem normSq_derivative_lower_of_residual
    {parameter point : Gaussian.Basic.Canonical} (lower : Fraction.Rational) (positive : 0 < lower)
    (parameterLower : lower ≤ Norm.Basic.normSq parameter)
    (degree : Data.Nat.Positive.RootDegree)
    (residualSmall : Norm.Basic.normSq ((rootPolynomial parameter degree).eval point) ≤ lower / 4) :
    min (1 / 8 : Fraction.Rational) (lower / 4) ≤ Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative (rootPolynomial parameter degree)).eval point) := by
  have quarterBound : lower / 4 ≤ Norm.Basic.normSq parameter / 4 :=
    Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct parameterLower
      (show (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹ by decide)
  have residual : Norm.Basic.normSq (point ^ degree.value - parameter) ≤
      Norm.Basic.normSq parameter / 4 := by
    rw [← Power.Gaussian.rootPolynomial_eval parameter point degree]
    exact residualSmall.trans quarterBound
  have powerLower : lower / 4 ≤ Norm.Basic.normSq point ^ degree.value :=
    quarterBound.trans
      (Data.Gaussian.Power.Residual.Bounds.normSq_power_lower_of_residual residual)
  have predecessorLower := Fraction.Power.Order.min_one_le_power_predecessor degree.positive powerLower
    (Gaussian.Norm.Basic.normSq_nonneg point)
  have clipped : min (1 / 8 : Fraction.Rational) (lower / 4) ≤ min 1 (lower / 4) :=
    Fraction.Order.Basic.le_min
      ((Fraction.Order.Basic.min_le_left _ _).trans (show (1 / 8 : Fraction.Rational) ≤ 1 by decide))
      (Fraction.Order.Basic.min_le_right _ _)
  have degreeCastLower : (1 : Fraction.Rational) ≤ (degree.value : Fraction.Rational) :=
    Fraction.Cast.Order.natCast_le_direct degree.positive
  have degreeNormLower : (1 : Fraction.Rational) ≤
      Norm.Basic.normSq (degree.value : Gaussian.Basic.Canonical) := by
    have identity : Norm.Basic.normSq (degree.value : Gaussian.Basic.Canonical) =
        (degree.value : Fraction.Rational) ^ 2 := by
      simp only [Norm.Basic.normSq, Data.Gaussian.Cast.natCast_re, Data.Gaussian.Cast.natCast_im]
      ring1
    rw [identity]
    simpa only [one_pow] using Fraction.Order.Arithmetic.pow_le_pow_direct
      (show (0 : Fraction.Rational) ≤ 1 by decide) degreeCastLower 2
  rw [Power.Gaussian.derivative_eval, Gaussian.Norm.Basic.normSq_mul, Data.Gaussian.Power.normSq_pow]
  calc
    min (1 / 8 : Fraction.Rational) (lower / 4) = 1 * min (1 / 8 : Fraction.Rational) (lower / 4) :=
      (Fraction.Field.one_mul _).symm
    _ ≤ Norm.Basic.normSq (degree.value : Gaussian.Basic.Canonical) *
        Norm.Basic.normSq point ^ (degree.value - 1) :=
      Fraction.Order.Arithmetic.mul_le_mul_direct degreeNormLower (clipped.trans predecessorLower)
        (Fraction.Order.Basic.le_min (by decide) (Fraction.Order.Field.div_nonneg_direct positive.le (by decide)))
        (Gaussian.Norm.Basic.normSq_nonneg _)

/-- Derivative separation of a power polynomial from a retained positive lower radicand quadrance.

A residual threshold of one quarter of the supplied lower bound forces a
positive predecessor-power quadrance. The clipped margin is uniform over
all radicands meeting that bound and all points of the original ambient box.
-/
def parameterDerivativeSeparation
    {parameter : Gaussian.Basic.Canonical} (lower : Fraction.Rational) (positive : 0 < lower)
    (parameterLower : lower ≤ Norm.Basic.normSq parameter)
    (degree : Data.Nat.Positive.RootDegree) (ambient : Box) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient where
  threshold := lower / 4
  threshold_pos := Fraction.Order.Field.div_pos_direct positive (by decide)
  margin := min (1 / 8) (lower / 4)
  margin_pos := Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct positive (by decide))
  lower := by
    intro point _inside residualSmall
    exact normSq_derivative_lower_of_residual lower positive parameterLower degree residualSmall

/-- Uniform finite derivative separation for a power polynomial whose radicand has quadrance one.

The original threshold one quarter and margin one eighth are retained
exactly. The same general lower-radicand construction proves the separation,
without requiring a completed root or a compactness argument.
-/
def unitParameterDerivativeSeparation
    {parameter : Basic.Canonical} (parameterUnit : Norm.Basic.normSq parameter = 1)
    (degree : Data.Nat.Positive.RootDegree) (_degreeAtLeastTwo : 2 ≤ degree.value) (ambient : Box) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (rootPolynomial parameter degree) ambient where
  threshold := 1 / 4
  threshold_pos := by decide
  margin := 1 / 8
  margin_pos := by decide
  lower := by
    intro point inside residualSmall
    let general := parameterDerivativeSeparation 1 (by decide)
      (by rewrite [parameterUnit]; exact Fraction.Order.Basic.le_refl _)
      degree ambient
    have bounded := general.lower inside residualSmall
    change min (1 / 8 : Fraction.Rational) (1 / 4) ≤ _ at bounded
    exact (show min (1 / 8 : Fraction.Rational) (1 / 4) = 1 / 8 by decide) ▸ bounded

/-- Uniform power-polynomial derivative separation at an actual point of a retained clear affine segment.

Every unit-interval parameter uses the original segment's same positive
polynomial clearance. Consequently the residual threshold and derivative
margin are identical throughout the whole polynomial image of that segment.
-/
def ofClearSegment
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (degree : Data.Nat.Positive.RootDegree) (rootAmbient : Box)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (rootPolynomial (polynomial.eval (segment.pointAt parameter)) degree) rootAmbient :=
  parameterDerivativeSeparation segment.clearanceBound segment.clearanceBound_positive
    (segment.clearanceBound_le_eval_normSq (segment.pointAt_onCertifiedLine parameter inside)) degree rootAmbient

/-- The actual segment supplies the same quarter-clearance residual threshold at every parameter. -/
theorem ofClearSegment_threshold
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (degree : Data.Nat.Positive.RootDegree) (rootAmbient : Box)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    (ofClearSegment segment degree rootAmbient parameter inside).threshold = segment.clearanceBound / 4 := rfl

/-- The actual segment supplies the same positive clipped derivative margin at every parameter. -/
theorem ofClearSegment_margin
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (degree : Data.Nat.Positive.RootDegree) (rootAmbient : Box)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    (ofClearSegment segment degree rootAmbient parameter inside).margin =
      min (1 / 8) (segment.clearanceBound / 4) := rfl

end Purelib.Polynomial.Power.Gaussian.DerivativeSeparation

end
