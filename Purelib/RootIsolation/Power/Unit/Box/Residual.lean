module

import Purelib.Polynomial.Dense.Gaussian.GCD

import Purelib.Data.Rat.Fraction.Cast.Order

import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse

import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Sign.CauchyComparison
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Power.Gaussian
public import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Newton
import Purelib.RootIsolation.Power.Unit.Radius
import Purelib.RootIsolation.Power.Unit.Source
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Certificate
import Purelib.Polynomial.Power.Gaussian.DerivativeSeparation
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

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

namespace Purelib.RootIsolation.Power.Unit.Box.Residual

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- Every displayed point of a robust owner has uniformly small residual.
The estimate is obtained from the source-anchor residual, the explicit
Newton displacement, and the finite Horner Lipschitz majorant. -/
theorem unitRobustBox_residual_le
    {parameter point : Basic.Canonical} (parameterNonzero : parameter ≠ 0)
    (parameterUnit : normSq parameter = 1)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value)
    (inside : (unitRobustBox parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).Contains point) :
    normSq ((Power.Gaussian.rootPolynomial parameter degree).eval point) ≤
      (1 / 32 : Fraction.Rational) := by
  let p := Power.Gaussian.rootPolynomial parameter degree
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox p
  let source := Source.unitRobustSourceState parameterNonzero parameterUnit degree
    degreeAtLeastTwo index
  let newton := Newton.unitRobustNewton parameterNonzero parameterUnit degree
    degreeAtLeastTwo index
  let r := Radius.unitRobustRadius parameterUnit degree degreeAtLeastTwo
  let lipschitz := Bounds.Box.denseLipschitzBound p ambient
  let eighth : Fraction.Rational := 1 / 8
  have radiusPositive : 0 < r :=
    Radius.unitRobustRadius_pos parameterUnit degree degreeAtLeastTwo
  have radiusLeOne : r ≤ 1 :=
    (Radius.unitRobustRadius_le_eighth parameterUnit degree degreeAtLeastTwo).trans
      (by decide)
  have radiusSquareLe : r ^ 2 ≤ r := by
    rw [pow_two]
    calc
      r * r ≤ 1 * r :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct radiusLeOne
          radiusPositive.le
      _ = r := by ring1
  have pointCenterDistance : normSq (point - newton.point) ≤ 2 * r ^ 2 := by
    exact Box.Square.Centered.centeredSquare_normSq_sub_center_le newton.point
      radiusPositive.le (by simpa only [unitRobustBox] using inside)
  have centerAnchorDistance :
      normSq (newton.point - source.box.anchor) ≤ r ^ 2 :=
    unitRobustNewton_displacement_le_radius_sq parameterNonzero parameterUnit
      degree degreeAtLeastTwo index
  have pointAnchorIdentity :
      point - source.box.anchor =
        (point - newton.point) + (newton.point - source.box.anchor) := by
    apply Basic.ext <;>
      simp only [Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im] <;> ring1
  have pointAnchorDistance :
      normSq (point - source.box.anchor) ≤ 6 * r ^ 2 := by
    rw [pointAnchorIdentity]
    calc
      normSq ((point - newton.point) +
          (newton.point - source.box.anchor)) ≤
        2 * (normSq (point - newton.point) +
          normSq (newton.point - source.box.anchor)) :=
        Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * (2 * r ^ 2 + r ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (add_le_add pointCenterDistance centerAnchorDistance) (by decide)
      _ = 6 * r ^ 2 := by ring1
  have pointAmbient : ambient.Contains point :=
    (unitRobustBox_refinesAmbient parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).contains inside
  have anchorAmbient : ambient.Contains source.box.anchor :=
    source.refinesAmbient.contains source.box.contains_anchor
  have variation :
      normSq (p.eval point - p.eval source.box.anchor) ≤
        6 * eighth ^ 3 := by
    have raw :=
      Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound p
        pointAmbient anchorAmbient
    have lipschitzRadiusSquare : lipschitz * r ^ 2 ≤ eighth ^ 3 := by
      calc
        lipschitz * r ^ 2 ≤ lipschitz * r :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            radiusSquareLe
            (Bounds.Box.denseLipschitzBound_pos p ambient).le
        _ = r * lipschitz := by ring1
        _ ≤ eighth ^ 3 := by
          simpa only [eighth] using
            Radius.unitRobustRadius_mul_lipschitz_le parameterUnit degree
              degreeAtLeastTwo
    calc
      normSq (p.eval point - p.eval source.box.anchor) ≤
          lipschitz * normSq (point - source.box.anchor) := raw
      _ ≤ lipschitz * (6 * r ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          pointAnchorDistance
          (Bounds.Box.denseLipschitzBound_pos p ambient).le
      _ = 6 * (lipschitz * r ^ 2) := by ring1
      _ ≤ 6 * eighth ^ 3 :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          lipschitzRadiusSquare (by decide)
  have quarterRadiusLeEighth : r / 4 ≤ eighth := by
    have inverseFourLeOne : (4 : Fraction.Rational)⁻¹ ≤ 1 := by
      have quarterLeOne : (1 / 4 : Fraction.Rational) ≤ 1 := by decide
      rw [Fraction.Field.div_eq_mul_inv_direct] at quarterLeOne
      calc
        (4 : Fraction.Rational)⁻¹ = 1 * (4 : Fraction.Rational)⁻¹ := by ring1
        _ ≤ 1 := quarterLeOne
    calc
      r / 4 ≤ r := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        calc
          r * (4 : Fraction.Rational)⁻¹ ≤ r * 1 :=
            Arithmetic.mul_le_mul_of_nonneg_left_direct
              inverseFourLeOne radiusPositive.le
          _ = r := by ring1
      _ ≤ eighth := by
        simpa only [eighth] using
          Radius.unitRobustRadius_le_eighth parameterUnit degree degreeAtLeastTwo
  have anchorResidual : normSq (p.eval source.box.anchor) ≤ eighth ^ 3 := by
    have sourceBound :=
      Source.unitRobustSourceState_anchorResidual_le_displacementBudget
      parameterNonzero parameterUnit degree degreeAtLeastTwo index
    have actual := newton.residual
    have squareBound := Arithmetic.pow_le_pow_direct
      (Field.div_nonneg_direct radiusPositive.le (by decide))
      quarterRadiusLeEighth 2
    calc
      normSq (p.eval source.box.anchor) ≤
          Bounds.Box.Residual.anchorResidualBound p ambient source.box :=
        actual
      _ ≤ (1 / 8 : Fraction.Rational) * (r / 4) ^ 2 := sourceBound
      _ ≤ eighth * eighth ^ 2 := by
        simpa only [eighth] using
        Arithmetic.mul_le_mul_of_nonneg_left_direct squareBound
          (by decide)
      _ = eighth ^ 3 := by ring1
  have valueIdentity : p.eval point =
      (p.eval point - p.eval source.box.anchor) + p.eval source.box.anchor := by
    apply Basic.ext <;>
      simp only [Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im] <;> ring1
  rw [valueIdentity]
  have coefficientBound : 14 * eighth ≤ (2 : Fraction.Rational) := by
    simp only [eighth]
    decide
  have eighthSquareNonnegative : 0 ≤ eighth ^ 2 :=
    Arithmetic.pow_nonneg_direct
      (by simpa only [eighth] using
        (show (0 : Fraction.Rational) ≤ 1 / 8 by decide)) 2
  have residualBudget : 14 * eighth ^ 3 ≤ 1 / 32 := by
    have squareNonnegative : 0 ≤ eighth ^ 2 :=
      eighthSquareNonnegative
    calc
      14 * eighth ^ 3 = (14 * eighth) * eighth ^ 2 := by ring1
      _ ≤ 2 * eighth ^ 2 :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          coefficientBound squareNonnegative
      _ = 1 / 32 := by simp only [eighth]; decide
  calc
    normSq ((p.eval point - p.eval source.box.anchor) +
        p.eval source.box.anchor) ≤
      2 * (normSq (p.eval point - p.eval source.box.anchor) +
        normSq (p.eval source.box.anchor)) := Norm.Bounds.normSq_add_le_two _ _
    _ ≤ 2 * (6 * eighth ^ 3 + eighth ^ 3) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add variation anchorResidual) (by decide)
    _ = 14 * eighth ^ 3 := by ring1
    _ ≤ 1 / 32 := residualBudget
end Purelib.RootIsolation.Power.Unit.Box.Residual

end

public section

namespace Purelib.RootIsolation.Power.Unit.Box.Residual

open Purelib.Data.Gaussian

/-- Two points of the same original robust unit owner satisfy its uniform inverse displacement bound.

The retained radius pays the full robust box's diagonal. The original
all-point residual bound makes the derivative margin one eighth at the
second point, so the same original polynomial-value difference controls
both actual points with coefficient thirty-two.
-/
theorem normSq_sub_le_value_difference
    {parameter : Basic.Canonical} (nonzero : parameter ≠ 0)
    (unit : Norm.Basic.normSq parameter = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) {first second : Basic.Canonical}
    (firstInside : (Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index).Contains first)
    (secondInside : (Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index).Contains second) :
    Norm.Basic.normSq (first - second) ≤
      32 * Norm.Basic.normSq
        ((Power.Gaussian.rootPolynomial parameter degree).eval first -
          (Power.Gaussian.rootPolynomial parameter degree).eval second) := by
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial
  let box := Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index
  let radius := Power.Unit.Radius.unitRobustRadius unit degree atLeastTwo
  let remainder := Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient
  let separation := Power.Gaussian.DerivativeSeparation.unitParameterDerivativeSeparation
    unit degree atLeastTwo ambient
  have radiusPositive : 0 < radius := Power.Unit.Radius.unitRobustRadius_pos unit degree atLeastTwo
  have remainderPositive : 0 < remainder :=
    Bounds.Box.Taylor.denseTaylorRemainderBound_pos polynomial ambient
  have refines : box.Refines ambient :=
    Power.Unit.Box.unitRobustBox_refinesAmbient nonzero unit degree atLeastTwo index
  have diagonal : box.diagonalSq ≤ separation.margin / (4 * remainder) := by
    apply (Fraction.Order.Field.le_div_iff_pos
      (Order.Arithmetic.mul_pos_direct (by decide) remainderPositive)).mpr
    have raw := Power.Unit.Radius.unitRobustRadius_taylor unit degree atLeastTwo
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 32) (n := 72) (by decide))
      (Order.Arithmetic.mul_nonneg_direct remainderPositive.le
        (Order.Arithmetic.sq_nonneg_direct radius))
    have diagonalEq : box.diagonalSq = 8 * radius ^ 2 :=
      Box.Square.Centered.Affine.centeredSquare_diagonalSq _ radiusPositive.le
    calc
      box.diagonalSq * (4 * remainder) = 32 * (remainder * radius ^ 2) := by
        rewrite [diagonalEq]
        ring1
      _ ≤ 72 * (remainder * radius ^ 2) := scaled
      _ = 2 * (36 * remainder * radius ^ 2) := by ring1
      _ ≤ separation.margin := raw
  have residualSmall := Power.Unit.Box.Residual.unitRobustBox_residual_le
    nonzero unit degree atLeastTwo index secondInside
  have residualThreshold : Norm.Basic.normSq (polynomial.eval second) ≤ separation.threshold := by
    change Norm.Basic.normSq (polynomial.eval second) ≤ (1 / 4 : Fraction.Rational)
    have thresholdOrder : (1 / 32 : Fraction.Rational) ≤ 1 / 4 := by
      apply Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (show (0 : Fraction.Rational) ≤ 1 by decide)
      · change (0 : Fraction.Rational) < ((4 : Nat) : Fraction.Rational)
        exact Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)
      · change ((4 : Nat) : Fraction.Rational) ≤ ((32 : Nat) : Fraction.Rational)
        exact Fraction.Cast.Order.natCast_le_direct (m := 4) (n := 32) (by decide)
    exact residualSmall.trans thresholdOrder
  have derivativeLower : separation.margin ≤
      Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative polynomial).eval second) :=
    separation.lower (refines.contains secondInside) residualThreshold
  have raw := Bounds.Box.Inverse.normSq_sub_le polynomial refines
    separation.margin_pos diagonal firstInside secondInside derivativeLower
  have scalar : 4 * Norm.Basic.normSq (polynomial.eval first - polynomial.eval second) /
      separation.margin = 32 * Norm.Basic.normSq (polynomial.eval first - polynomial.eval second) := by
    change (4 * _) * (1 / 8 : Fraction.Rational)⁻¹ = 32 * _
    rewrite [show (1 / 8 : Fraction.Rational)⁻¹ = 8 by decide]
    ring1
  exact raw.trans_eq scalar

/-- Two approximate power roots in the same unit box obey a common displacement bound.

The two radicands and residual allowances may differ. Both points remain in
one original robust box, whose inverse estimate controls their displacement
by the displayed radicand difference and the two retained residuals.
-/
theorem normSq_sub_le_radicand_and_residuals
    {parameter : Basic.Canonical} (nonzero : parameter ≠ 0)
    (unit : Norm.Basic.normSq parameter = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value) {first second firstParameter secondParameter : Basic.Canonical}
    {firstError secondError : Fraction.Rational}
    (firstInside : (Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index).Contains first)
    (secondInside : (Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index).Contains second)
    (firstResidual : Norm.Basic.normSq (first ^ degree.value - firstParameter) ≤ firstError)
    (secondResidual : Norm.Basic.normSq (second ^ degree.value - secondParameter) ≤ secondError) :
    Norm.Basic.normSq (first - second) ≤
      128 * (Norm.Basic.normSq (firstParameter - secondParameter) + firstError + secondError) := by
  have residuals : Norm.Basic.normSq
      ((first ^ degree.value - firstParameter) - (second ^ degree.value - secondParameter)) ≤
      2 * (firstError + secondError) :=
    (Norm.Bounds.normSq_sub_le_two _ _).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct firstResidual secondResidual) (by decide))
  have identity : (Power.Gaussian.rootPolynomial parameter degree).eval first -
      (Power.Gaussian.rootPolynomial parameter degree).eval second =
      (firstParameter - secondParameter) +
        ((first ^ degree.value - firstParameter) - (second ^ degree.value - secondParameter)) := by
    rewrite [Power.Gaussian.rootPolynomial_eval, Power.Gaussian.rootPolynomial_eval]
    ring1
  have values : Norm.Basic.normSq ((Power.Gaussian.rootPolynomial parameter degree).eval first -
      (Power.Gaussian.rootPolynomial parameter degree).eval second) ≤
      4 * (Norm.Basic.normSq (firstParameter - secondParameter) + firstError + secondError) := by
    rewrite [identity]
    calc
      _ ≤ 2 * (Norm.Basic.normSq (firstParameter - secondParameter) + Norm.Basic.normSq
          ((first ^ degree.value - firstParameter) - (second ^ degree.value - secondParameter))) :=
        Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * (Norm.Basic.normSq (firstParameter - secondParameter) + 2 * (firstError + secondError)) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) residuals) (by decide)
      _ = 2 * Norm.Basic.normSq (firstParameter - secondParameter) + 4 * (firstError + secondError) := by ring1
      _ ≤ 4 * Norm.Basic.normSq (firstParameter - secondParameter) + 4 * (firstError + secondError) :=
        Order.Arithmetic.add_le_add_direct
          (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
            (show (2 : Fraction.Rational) ≤ 4 by decide) (Norm.Basic.normSq_nonneg _))
          (Fraction.Order.Basic.le_refl _)
      _ = 4 * (Norm.Basic.normSq (firstParameter - secondParameter) + firstError + secondError) := by ring1
  exact ((normSq_sub_le_value_difference nonzero unit degree atLeastTwo index firstInside secondInside).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct values
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (Nat.zero_le 32)))).trans_eq (by ring1)

/-- A point of the original robust unit box has common-factor endpoint correction two at an axis parameter.

The same indexed box pays the actual positive-power residual. Multiplying
both polynomial images by one plus i doubles its squared norm, while the
actual axis target has both coordinate squares equal to one.
-/
theorem unitRobustBox_common_correction
    {parameter point : Basic.Canonical} (nonzero : parameter ≠ 0)
    (unit : Norm.Basic.normSq parameter = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) (index : Fin degree.value)
    (inside : (Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index).Contains point)
    (realSquare : (((⟨1, 1⟩ : Basic.Canonical) * parameter).re) ^ 2 = (1 : Fraction.Rational))
    (imaginarySquare : (((⟨1, 1⟩ : Basic.Canonical) * parameter).im) ^ 2 = (1 : Fraction.Rational)) :
    Sign.CauchyComparison.vertexHomotopyCorrection2
      ((⟨1, 1⟩ : Basic.Canonical) * point ^ degree.value)
      ((⟨1, 1⟩ : Basic.Canonical) * parameter) = 2 := by
  have residual : Norm.Basic.normSq (point ^ degree.value - parameter) ≤ (1 / 32 : Fraction.Rational) :=
    (congrArg Norm.Basic.normSq (Power.Gaussian.rootPolynomial_eval parameter point degree)).symm.trans_le
      (unitRobustBox_residual_le nonzero unit degree atLeastTwo index inside)
  exact Sign.CauchyComparison.vertexHomotopyCorrection2_common_eq_two
    (point ^ degree.value) parameter residual realSquare imaginarySquare

end Purelib.RootIsolation.Power.Unit.Box.Residual

end
