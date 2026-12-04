module

public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Whole-cell bounds for actual polynomial samples

A bound on the same actual displaced coefficient at every original unit
parameter bounds its retained integral sample. The existing finite primitive
comparison removes its genuine polynomial remainder; no integral estimate
is assumed and no replacement cell is constructed.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Basic.CellModel

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Segment
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Geometry.Rational

/-- The empty original dense table is the zero local primitive. -/
private def zeroValue : Dense.Basic.DensePolynomial Canonical := ⟨[]⟩

/-- The actual derivative of that same empty original table reads zero. -/
private theorem zeroValue_derivative (point : Canonical) :
    (Dense.Gaussian.GCD.derivative zeroValue).eval point = 0 := rfl

/-- The zero primitive's actual residual is precisely the same displaced original cell coefficient. -/
private theorem zero_residual (cell : CellModel) (parameter : Rational) :
    (Primitive.residualPolynomial cell zeroValue).eval
        (Affine.line 0 1 parameter) =
      -(cell.displacement * Evaluation.eval cell.polynomial ⟨parameter, 0⟩) := by
  dsimp only [Primitive.residualPolynomial]
  rewrite [Dense.Basic.DensePolynomial.eval_sub, zeroValue_derivative, Primitive.displacedPolynomial,
    Ascending.Gaussian.Dense.Evaluation.toDense_eval, Evaluation.eval_scale]
  have unitParameter : Affine.line (0 : Canonical) 1 parameter = ⟨parameter, 0⟩ := by
    change (0 : Canonical) + (⟨parameter, 0⟩ : Canonical) * 1 = _
    rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.zero_add]
    rfl
  rewrite [unitParameter, Gaussian.Basic.zero_sub]
  rfl

/-- A whole-unit-interval bound on the original displaced coefficient bounds the same actual cell sample. -/
theorem integralSample_normSq_le (cell : CellModel) (bound : Rational)
    (uniform : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Canonical.normSq (cell.displacement *
        Evaluation.eval cell.polynomial ⟨parameter, 0⟩) ≤ bound) :
    Canonical.normSq cell.integralSample ≤ 2 * bound := by
  have residual : Primitive.ResidualBound cell zeroValue bound := by
    intro parameter inside
    rewrite [zero_residual, Gaussian.Norm.Basic.normSq_neg, Gaussian.Norm.Basic.normSq_eq_canonical]
    exact uniform parameter inside.1 inside.2
  let comparison : Primitive.Comparison cell := Primitive.Comparison.ofBound cell zeroValue bound residual
  have estimate := comparison.integral_error_le
  change Gaussian.Norm.Basic.normSq ((0 : Canonical) - 0 - cell.integralSample) ≤ 2 * bound at estimate
  rewrite [Gaussian.Basic.sub_self, Gaussian.Basic.zero_sub, Gaussian.Norm.Basic.normSq_neg,
    Gaussian.Norm.Basic.normSq_eq_canonical] at estimate
  exact estimate

/-- A whole-cell bound on the original coefficient pays the same geometric displacement quadrance exactly once. -/
theorem integralSample_normSq_le_of_coefficient (cell : CellModel) (bound : Rational)
    (uniform : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Canonical.normSq (Evaluation.eval cell.polynomial ⟨parameter, 0⟩) ≤ bound) :
    Canonical.normSq cell.integralSample ≤ 2 * (Canonical.normSq cell.displacement * bound) := by
  apply integralSample_normSq_le cell (Canonical.normSq cell.displacement * bound)
  intro parameter lower upper
  rewrite [Canonical.normSq_mul]
  exact Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (uniform parameter lower upper) (Canonical.normSq_nonneg _)

/-- A coefficient vanishing throughout the original unit cell has zero actual integral sample. -/
theorem integralSample_eq_zero_of_coefficient (cell : CellModel)
    (zero : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Evaluation.eval cell.polynomial ⟨parameter, 0⟩ = 0) :
    cell.integralSample = 0 := by
  have upper := cell.integralSample_normSq_le_of_coefficient 0 (by
    intro parameter lower upper
    rewrite [zero parameter lower upper, Canonical.normSq_zero]
    exact Basic.le_refl 0)
  rewrite [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.mul_zero_direct] at upper
  exact (Canonical.normSq_eq_zero cell.integralSample).mp
    (Basic.le_antisymm _ _ upper (Canonical.normSq_nonneg _))

/-- A whole-cell comparison of the two original displaced coefficients bounds their signed actual sample difference.

Both original cells keep their endpoint, polynomial and observation owners.
Their actual displaced coefficient tables supply finite primitives on the
same unit parameter interval. Finite refinement removes the polynomial
remainders; the supplied unit factor acts on the second original sample.
-/
theorem integralSample_signed_normSq_le (left right : CellModel) (sign : Canonical)
    (unit : Norm.Basic.normSq sign = 1) (bound : Rational)
    (uniform : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (left.displacement * Evaluation.eval left.polynomial ⟨parameter, 0⟩ -
        sign * (right.displacement * Evaluation.eval right.polynomial ⟨parameter, 0⟩)) ≤ bound) :
    Norm.Basic.normSq (left.integralSample - sign * right.integralSample) ≤ 2 * bound := by
  let first := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial left) Primitive.unitBox
  let second := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial right) Primitive.unitBox
  have estimate := Comparison.DensePrimitive.difference_increment_le
    first second sign 0 1 unit Primitive.unitInterval
    (fun _ inside => Primitive.unitLine_inside inside) (fun _ inside => Primitive.unitLine_inside inside) bound
    (by
      intro parameter inside
      have unitParameter : Affine.line (0 : Canonical) 1 parameter = ⟨parameter, 0⟩ := by
        change (0 : Canonical) + (⟨parameter, 0⟩ : Canonical) * 1 = _
        rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.zero_add]
        rfl
      rewrite [Primitive.displacedPolynomial, Primitive.displacedPolynomial,
        Ascending.Gaussian.Dense.Evaluation.toDense_eval, Ascending.Gaussian.Dense.Evaluation.toDense_eval,
        Evaluation.eval_scale, Evaluation.eval_scale, unitParameter]
      exact uniform parameter inside.1 inside.2)
    (first := 1) (last := 0) ⟨by decide, Basic.le_refl 1⟩
    ⟨Basic.le_refl 0, by decide⟩
  have unitOne : Affine.line (0 : Canonical) 1 1 = 1 := by
    change (0 : Canonical) + 1 * 1 = 1
    ring1
  rewrite [unitOne, Affine.line_zero,
    show Norm.Basic.normSq (1 : Canonical) = 1 by decide,
    show (1 - 0 : Rational) ^ 2 = 1 by decide,
    Rat.Fraction.Field.mul_one_direct, Rat.Fraction.Field.mul_one_direct,
    Primitive.displacedPrimitive_increment left, Primitive.displacedPrimitive_increment right] at estimate
  exact estimate

/-- Agreement of the actual displaced coefficients on their common unit parameter identifies both original samples. -/
theorem integralSample_eq_of_displaced_coefficient (left right : CellModel)
    (equal : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      left.displacement * Evaluation.eval left.polynomial ⟨parameter, 0⟩ =
        right.displacement * Evaluation.eval right.polynomial ⟨parameter, 0⟩) :
    left.integralSample = right.integralSample := by
  have upper := integralSample_signed_normSq_le left right 1 (by decide) 0 (by
    intro parameter lower upper
    rewrite [Gaussian.Basic.one_mul, equal parameter lower upper, Gaussian.Basic.sub_self, Norm.Basic.normSq_zero]
    exact Basic.le_refl 0)
  rewrite [Gaussian.Basic.one_mul, Rat.Fraction.Field.mul_zero_direct] at upper
  exact Gaussian.Basic.gaussian_eq_of_sub_eq_zero ((Norm.Basic.normSq_eq_zero).mp
    (Basic.le_antisymm _ _ upper (Norm.Basic.normSq_nonneg _)))

/-- Opposite actual displaced coefficients cancel the same two original finite integral samples. -/
theorem integralSample_add_eq_zero_of_displaced_coefficient (left right : CellModel)
    (opposite : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      left.displacement * Evaluation.eval left.polynomial ⟨parameter, 0⟩ +
        right.displacement * Evaluation.eval right.polynomial ⟨parameter, 0⟩ = 0) :
    left.integralSample + right.integralSample = 0 := by
  have upper := integralSample_signed_normSq_le left right (-1) (by decide) 0 (by
    intro parameter lower upper
    have signed : left.displacement * Evaluation.eval left.polynomial ⟨parameter, 0⟩ -
        (-1) * (right.displacement * Evaluation.eval right.polynomial ⟨parameter, 0⟩) =
        left.displacement * Evaluation.eval left.polynomial ⟨parameter, 0⟩ +
          right.displacement * Evaluation.eval right.polynomial ⟨parameter, 0⟩ := by ring1
    rewrite [signed, opposite parameter lower upper, Norm.Basic.normSq_zero]
    exact Basic.le_refl 0)
  have signed : left.integralSample - (-1) * right.integralSample =
      left.integralSample + right.integralSample := by ring1
  rewrite [signed, Rat.Fraction.Field.mul_zero_direct] at upper
  exact (Norm.Basic.normSq_eq_zero).mp
    (Basic.le_antisymm _ _ upper (Norm.Basic.normSq_nonneg _))

/-- A whole-cell additive coefficient bound controls the same three original integral samples.

The two right-hand displaced polynomial tables are added only inside this
proof. Their exact finite primitive integrals identify the original sample
sum, and the existing unit-cell comparison pays the displayed residual.
No source cell, observation or integration program is replaced.
-/
theorem integralSample_add_normSq_le (source target correction : CellModel) (bound : Rational)
    (uniform : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq (source.displacement * Evaluation.eval source.polynomial ⟨parameter, 0⟩ -
        (target.displacement * Evaluation.eval target.polynomial ⟨parameter, 0⟩ +
          correction.displacement * Evaluation.eval correction.polynomial ⟨parameter, 0⟩)) ≤ bound) :
    Norm.Basic.normSq (source.integralSample - (target.integralSample + correction.integralSample)) ≤
      2 * bound := by
  let combined := CellModel.exact 0 1
    (Arithmetic.add (Arithmetic.scale target.displacement target.polynomial)
      (Arithmetic.scale correction.displacement correction.polynomial))
  have displacement : combined.displacement = 1 := by
    change (1 : Canonical) - 0 = 1
    exact Gaussian.Basic.sub_zero _
  have sample : combined.integralSample = target.integralSample + correction.integralSample := by
    dsimp only [CellModel.integralSample]
    rewrite [displacement]
    change (1 : Canonical) * Integral.definiteIntegral
      (Arithmetic.add (Arithmetic.scale target.displacement target.polynomial)
        (Arithmetic.scale correction.displacement correction.polynomial)) 0 1 = _
    rewrite [Gaussian.Basic.one_mul, Integral.definiteIntegral_add,
      Integral.definiteIntegral_scale, Integral.definiteIntegral_scale]
    rfl
  have estimate := integralSample_signed_normSq_le source combined 1 (by decide) bound (by
    intro parameter lower upper
    rewrite [Gaussian.Basic.one_mul, displacement, Gaussian.Basic.one_mul]
    change Norm.Basic.normSq (source.displacement * Evaluation.eval source.polynomial ⟨parameter, 0⟩ -
      Evaluation.eval (Arithmetic.add (Arithmetic.scale target.displacement target.polynomial)
        (Arithmetic.scale correction.displacement correction.polynomial)) ⟨parameter, 0⟩) ≤ bound
    rewrite [Evaluation.eval_add, Evaluation.eval_scale, Evaluation.eval_scale]
    exact uniform parameter lower upper)
  rewrite [Gaussian.Basic.one_mul, sample] at estimate
  exact estimate

end Purelib.Integration.Polynomial.Gaussian.Cell.Basic.CellModel
