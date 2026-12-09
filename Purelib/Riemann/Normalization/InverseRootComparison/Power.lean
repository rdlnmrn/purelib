module

public import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Semiring.Normalization
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Bounds

/-!
# Finite alignment of reciprocal powers with one supplied root reading

The mismatch from the identity root has zero constant and linear terms
under the same inverse-degree payment. Its original finite Taylor table
contracts that mismatch, while the actual supplied root residual remains
an explicit forcing term. No power-residual-only branch choice is used.
-/

public section

namespace Purelib.Riemann.Normalization.InverseRootComparison.Power

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Polynomial
open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate Gaussian Polynomial Box)
open Purelib.Data.Gaussian.Basic.Canonical hiding
  normSq normSq_nonneg normSq_mul normSq_zero normSq_one normSq_neg
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul normSq_zero normSq_one normSq_neg)

/-- The retained affine polynomial whose value is one minus its supplied argument. -/
private def unitMinus : Polynomial :=
  Basic.DensePolynomial.constant 1 - Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial

/-- The same finite affine table reads one minus its supplied argument. -/
private theorem unitMinus_eval (point : Gaussian) : unitMinus.eval point = 1 - point := by
  rw [unitMinus, Basic.DensePolynomial.eval_sub, Basic.DensePolynomial.eval_constant,
    Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial_eval]

/-- The same affine table has constant derivative minus one. -/
private theorem unitMinus_derivative (point : Gaussian) :
    (Dense.Derivative.derivative unitMinus).eval point = -1 := by
  have coordinateDerivative :
      (Dense.Derivative.derivative Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial).eval point = 1 := by
    rw [Dense.Derivative.eval_derivative]
    change (0 * point + 0) * point + (0 * point + 1) = (1 : Gaussian)
    ring1
  rw [unitMinus, Dense.Derivative.eval_derivative_sub, Dense.Power.eval_derivative_constant,
    coordinateDerivative]
  ring1

/-- The identity-root mismatch after the unperturbed reciprocal-power correction. -/
def mismatch (power : Nat) (inverse point : Gaussian) : Gaussian :=
  1 - (1 - point) * (1 + inverse * (1 - (1 - point) ^ power))

/-- The finite polynomial for the same identity-root mismatch update. -/
def mismatchPolynomial (power : Nat) (inverse : Gaussian) : Polynomial :=
  Basic.DensePolynomial.constant 1 - unitMinus *
    (Basic.DensePolynomial.constant 1 +
      (Basic.DensePolynomial.constant 1 - Dense.Power.power unitMinus power).scale inverse)

/-- The supplied finite mismatch table reads the original scalar update. -/
theorem mismatchPolynomial_eval (power : Nat) (inverse point : Gaussian) :
    (mismatchPolynomial power inverse).eval point = mismatch power inverse point := by
  rw [mismatchPolynomial, Basic.DensePolynomial.eval_sub, Basic.DensePolynomial.eval_mul,
    Basic.DensePolynomial.eval_constant, unitMinus_eval, Basic.DensePolynomial.eval_add,
    Basic.DensePolynomial.eval_constant, Basic.DensePolynomial.eval_scale,
    Basic.DensePolynomial.eval_sub, Basic.DensePolynomial.eval_constant, Dense.Power.eval_power,
    unitMinus_eval]
  rfl

/-- The identity mismatch polynomial has zero constant value. -/
theorem mismatchPolynomial_zero (power : Nat) (inverse : Gaussian) :
    (mismatchPolynomial power inverse).eval 0 = 0 := by
  rw [mismatchPolynomial_eval, mismatch, Data.Gaussian.Basic.sub_zero, one_pow]
  ring1

/-- The same mismatch polynomial has no linear term when the actual inverse degree is paid. -/
theorem mismatchPolynomial_derivative_zero (power : Nat) (inverse : Gaussian)
    (inverseBalance : (power : Gaussian) * inverse = 1) :
    (Dense.Gaussian.GCD.derivative (mismatchPolynomial power inverse)).eval 0 = 0 := by
  have unitZero : unitMinus.eval 0 = 1 := (unitMinus_eval 0).trans (by ring1)
  have powerDerivative := Dense.Power.eval_derivative_power_mul unitMinus power (0 : Gaussian)
  rw [unitZero, unitMinus_derivative, mul_one, one_pow, mul_one] at powerDerivative
  change (Dense.Derivative.derivative (mismatchPolynomial power inverse)).eval 0 = 0
  rw [mismatchPolynomial, Dense.Derivative.eval_derivative_sub, Dense.Power.eval_derivative_constant,
    Dense.Derivative.eval_derivative_mul, unitMinus_derivative, Basic.DensePolynomial.eval_add,
    Basic.DensePolynomial.eval_constant, Basic.DensePolynomial.eval_scale,
    Basic.DensePolynomial.eval_sub, Basic.DensePolynomial.eval_constant, Dense.Power.eval_power,
    unitZero, one_pow, Dense.Derivative.eval_derivative_add, Dense.Power.eval_derivative_constant,
    Dense.Derivative.eval_derivative_scale, Dense.Derivative.eval_derivative_sub,
    Dense.Power.eval_derivative_constant, powerDerivative]
  have commute : inverse * (power : Gaussian) = 1 := (mul_comm _ _).trans inverseBalance
  calc
    _ = 1 - inverse * (power : Gaussian) := by ring1
    _ = 0 := by rw [commute]; ring1

/-- The original finite Taylor coefficient bounds the supplied mismatch polynomial quadratically. -/
theorem mismatch_quadratic (power : Nat) (inverse : Gaussian)
    (inverseBalance : (power : Gaussian) * inverse = 1)
    (polynomial : Polynomial) (polynomial_eq : polynomial = mismatchPolynomial power inverse)
    (coefficient : Coordinate) (coefficient_eq : coefficient =
      Box.Taylor.denseTaylorRemainderBound polynomial InverseRootPolynomial.Power.residualBox)
    {point : Gaussian} (unit : normSq point ≤ 1) :
    normSq (mismatch power inverse point) ≤ coefficient * normSq point ^ 2 := by
  have atZero : polynomial.eval 0 = 0 :=
    (congrArg (fun current : Polynomial => current.eval 0) polynomial_eq).trans
      (mismatchPolynomial_zero power inverse)
  have derivativeZero : (Dense.Gaussian.GCD.derivative polynomial).eval 0 = 0 :=
    (congrArg (fun current : Polynomial => (Dense.Gaussian.GCD.derivative current).eval 0) polynomial_eq).trans
      (mismatchPolynomial_derivative_zero power inverse inverseBalance)
  have estimate := Box.Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound
    polynomial (InverseRootPolynomial.Power.residualBox_contains
      (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using unit))
    (InverseRootPolynomial.Power.residualBox_contains (residual := (0 : Gaussian))
      (by rw [Gaussian.Basic.Canonical.normSq_zero]; decide))
  rw [atZero, derivativeZero, zero_mul, Data.Gaussian.Basic.sub_zero, Data.Gaussian.Basic.sub_zero] at estimate
  have scalar : normSq (polynomial.eval point) ≤ Box.Taylor.denseTaylorRemainderBound
      polynomial InverseRootPolynomial.Power.residualBox * normSq point ^ 2 := by
    simpa only [-eq_self, -iff_self, Data.Gaussian.Basic.sub_zero, Gaussian.Norm.Basic.normSq_eq_canonical]
      using estimate
  have reading := (congrArg (fun current : Polynomial => current.eval point) polynomial_eq).trans
    (mismatchPolynomial_eval power inverse point)
  exact ((congrArg normSq reading).symm.trans_le scalar).trans_eq
    (congrArg (fun current : Coordinate => current * normSq point ^ 2) coefficient_eq).symm

/-- The same paid Taylor coefficient gives quarter contraction after the squared triangle factor two. -/
theorem mismatch_contracts (power : Nat) (inverse : Gaussian)
    (inverseBalance : (power : Gaussian) * inverse = 1)
    (polynomial : Polynomial) (polynomial_eq : polynomial = mismatchPolynomial power inverse)
    (coefficient : Coordinate) (coefficient_eq : coefficient =
      Box.Taylor.denseTaylorRemainderBound polynomial InverseRootPolynomial.Power.residualBox)
    {point : Gaussian} (unit : normSq point ≤ 1) (paid : normSq point ≤ 1 / (8 * coefficient)) :
    2 * normSq (mismatch power inverse point) ≤ normSq point / 4 := by
  have positive : 0 < coefficient := coefficient_eq.symm ▸
    Box.Taylor.denseTaylorRemainderBound_pos polynomial InverseRootPolynomial.Power.residualBox
  have denominatorPositive : 0 < 8 * coefficient := Arithmetic.mul_pos_direct (by decide) positive
  have cleared := (Field.le_div_iff_pos denominatorPositive).mp paid
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct cleared (normSq_nonneg point)
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (mismatch_quadratic power inverse inverseBalance polynomial polynomial_eq coefficient coefficient_eq unit)
    (by decide : (0 : Coordinate) ≤ 2)
  apply upper.trans
  apply (Field.le_div_iff_pos (by decide : (0 : Coordinate) < 4)).mpr
  exact (show (2 * (coefficient * normSq point ^ 2)) * 4 =
    normSq point * (normSq point * (8 * coefficient)) by ring1).trans_le (scaled.trans_eq (by ring1))

/-- The corrected mismatch separates the same finite identity-root update from the actual supplied root residual. -/
theorem correction_mismatch (power : Nat) (inverse parameter value root : Gaussian) :
    1 - root * (value * (1 + inverse * (1 - parameter * value ^ power))) =
      mismatch power inverse (1 - root * value) -
        inverse * (root ^ power - parameter) * value ^ power * (1 - (1 - root * value)) := by
  have powerEq : (1 - (1 - root * value)) ^ power = root ^ power * value ^ power := by
    rw [show 1 - (1 - root * value) = root * value by ring1,
      Algebra.Semiring.Normalization.product_pow]
  unfold mismatch
  rw [powerEq]
  ring1

/-- A small reciprocal-power residual gives the original normalized value bound at every positive power. -/
theorem normalized_value_bound (power : Nat) {parameter value : Gaussian}
    (small : normSq (1 - parameter * value ^ power) ≤ 1 / 16) :
    normSq parameter * normSq value ^ power ≤ 4 := by
  have identity : parameter * value ^ power = 1 - (1 - parameter * value ^ power) := by ring1
  calc
    _ = normSq (parameter * value ^ power) := by rw [normSq_mul, Gaussian.Power.normSq_pow]
    _ = normSq (1 - (1 - parameter * value ^ power)) := congrArg normSq identity
    _ ≤ 2 * (normSq (1 : Gaussian) + normSq (1 - parameter * value ^ power)) :=
      Gaussian.Norm.Bounds.normSq_sub_le_two _ _
    _ ≤ 2 * (1 + 1) := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct ((normSq_one : normSq (1 : Gaussian) = 1).le)
        (small.trans (by decide))) (by decide)
    _ = 4 := by decide

/-- One correction contracts identity-root mismatch and retains the original supplied root's explicit residual cost.

The original polynomial/table and coefficient are actual retained values.
Both unit and Taylor payments refer to the same mismatch; the forcing
term retains the same approximate root and inverse-degree scalar.
-/
theorem correction_mismatch_bound (power : Nat) (inverse : Gaussian)
    (inverseBalance : (power : Gaussian) * inverse = 1)
    (polynomial : Polynomial) (polynomial_eq : polynomial = mismatchPolynomial power inverse)
    (coefficient : Coordinate) (coefficient_eq : coefficient =
      Box.Taylor.denseTaylorRemainderBound polynomial InverseRootPolynomial.Power.residualBox)
    {parameter value root : Gaussian} {rootError : Coordinate}
    (rootErrorNonnegative : 0 ≤ rootError)
    (rootResidual : normSq (root ^ power - parameter) ≤ rootError * normSq parameter)
    (residualSmall : normSq (1 - parameter * value ^ power) ≤ 1 / 16)
    (unit : normSq (1 - root * value) ≤ 1)
    (paid : normSq (1 - root * value) ≤ 1 / (8 * coefficient)) :
    normSq (1 - root * (value * (1 + inverse * (1 - parameter * value ^ power)))) ≤ normSq (1 - root * value) / 4 +
        32 * normSq inverse * rootError := by
  let difference := 1 - root * value
  have normalized := normalized_value_bound power residualSmall
  have residualValue : normSq (root ^ power - parameter) * normSq value ^ power ≤ 4 * rootError := by
    calc
      _ ≤ (rootError * normSq parameter) * normSq value ^ power :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct rootResidual
          (Arithmetic.pow_nonneg_direct (normSq_nonneg value) power)
      _ = rootError * (normSq parameter * normSq value ^ power) := by ring1
      _ ≤ rootError * 4 := Arithmetic.mul_le_mul_of_nonneg_left_direct normalized rootErrorNonnegative
      _ = 4 * rootError := by ring1
  have factorBound : normSq (1 - difference) ≤ 4 := by
    calc
      _ ≤ 2 * (normSq (1 : Gaussian) + normSq difference) := Gaussian.Norm.Bounds.normSq_sub_le_two _ _
      _ ≤ 2 * (1 + 1) := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct ((normSq_one : normSq (1 : Gaussian) = 1).le) unit) (by decide)
      _ = 4 := by decide
  have forcing : normSq (inverse * (root ^ power - parameter) * value ^ power * (1 - difference)) ≤
      16 * normSq inverse * rootError := by
    rw [normSq_mul, normSq_mul, normSq_mul, Gaussian.Power.normSq_pow]
    have product : (normSq (root ^ power - parameter) * normSq value ^ power) * normSq (1 - difference) ≤
        (4 * rootError) * 4 :=
      Arithmetic.mul_le_mul_direct residualValue factorBound (normSq_nonneg _)
        (Arithmetic.mul_nonneg_direct (by decide) rootErrorNonnegative)
    calc
      _ = normSq inverse * ((normSq (root ^ power - parameter) * normSq value ^ power) *
        normSq (1 - difference)) := by ring1
      _ ≤ normSq inverse * ((4 * rootError) * 4) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct product (normSq_nonneg inverse)
      _ = 16 * normSq inverse * rootError := by ring1
  rw [correction_mismatch]
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_two (mismatch power inverse difference)
    (inverse * (root ^ power - parameter) * value ^ power * (1 - difference))
  have contracted := mismatch_contracts power inverse inverseBalance polynomial polynomial_eq
    coefficient coefficient_eq unit paid
  calc
    _ ≤ 2 * (normSq (mismatch power inverse difference) +
        normSq (inverse * (root ^ power - parameter) * value ^ power * (1 - difference))) := triangle
    _ = 2 * normSq (mismatch power inverse difference) +
        2 * normSq (inverse * (root ^ power - parameter) * value ^ power * (1 - difference)) := by ring1
    _ ≤ normSq difference / 4 + 2 * (16 * normSq inverse * rootError) :=
      Arithmetic.add_le_add_direct contracted (Arithmetic.mul_le_mul_of_nonneg_left_direct forcing (by decide))
    _ = normSq (1 - root * value) / 4 + 32 * normSq inverse * rootError := by ring1

namespace Model

variable {degree : Nat.Positive.RootDegree} {source : Polynomial} {box : Box}

/-- Every finite original power refinement retains its paid alignment with the same supplied root reading.

The initial mismatch and root-residual noise fit both the same unit box
and the cached finite Taylor payment. The original inverse scalar and
actual Model are threaded unchanged through the quarter schedule.
-/
theorem refine_mismatch_bound (model : InverseRootPolynomial.Model source box degree)
    (inverse : Gaussian) (inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree)
    (polynomial : Polynomial) (polynomial_eq : polynomial = mismatchPolynomial degree.value inverse)
    (coefficient : Coordinate) (coefficient_eq : coefficient =
      Box.Taylor.denseTaylorRemainderBound polynomial InverseRootPolynomial.Power.residualBox)
    (point : Gaussian) (inside : box.Contains point) (root : Gaussian)
    {initialBound rootError : Coordinate} (rootErrorNonnegative : 0 ≤ rootError)
    (rootResidual : normSq (root ^ degree.value - source.eval point) ≤ rootError * normSq (source.eval point))
    (initial : normSq (1 - root * model.value.eval point) ≤ initialBound)
    (unitBudget : initialBound + 64 * normSq inverse * rootError ≤ 1)
    (taylorBudget : initialBound + 64 * normSq inverse * rootError ≤ 1 / (8 * coefficient)) (index : Nat) :
    normSq (1 - root * (model.refinePower inverse inverse_eq index).value.eval point) ≤
      quarterRadius initialBound index + 64 * normSq inverse * rootError := by
  have inverseBalance : (degree.value : Gaussian) * inverse = 1 :=
    (congrArg (fun scalar : Gaussian => (degree.value : Gaussian) * scalar) inverse_eq).trans
      (InverseRootPolynomial.Power.inverse_balance degree)
  have initialNonnegative : 0 ≤ initialBound := (normSq_nonneg _).trans initial
  have noiseNonnegative : 0 ≤ 64 * normSq inverse * rootError := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
      (normSq_nonneg inverse)) rootErrorNonnegative
  have quarterNext : ∀ (scale : Coordinate) (position : Nat),
      quarterRadius scale position / 4 =
        quarterRadius scale (position + 1) := by
    intro scale position
    rw [quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, pow_succ,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
    ring1
  have budget : ∀ position, quarterRadius initialBound position +
      64 * normSq inverse * rootError ≤ initialBound + 64 * normSq inverse * rootError := by
    intro position
    exact Arithmetic.add_le_add_direct
      (quarterRadius_le_scale initialNonnegative position) (Basic.le_refl _)
  induction index with
  | zero =>
      have zeroValue : (model.refinePower inverse inverse_eq 0).value = model.value := rfl
      have zeroRadius : quarterRadius initialBound 0 = initialBound := by
        rw [quarterRadius_eq_mul_pow, pow_zero,
          Fraction.Field.mul_one_direct]
      have initialReading := congrArg (fun polynomial : Polynomial =>
        normSq (1 - root * polynomial.eval point)) zeroValue
      exact initialReading.trans_le ((initial.trans
        ((show initialBound = initialBound + 0 by ring1).trans_le
          (Arithmetic.add_le_add_direct (Basic.le_refl _) noiseNonnegative))).trans_eq
            (congrArg (fun scalar : Coordinate => scalar + 64 * normSq inverse * rootError) zeroRadius).symm)
  | succ index previous =>
      let current := model.refinePower inverse inverse_eq index
      have smallUnit : normSq (1 - root * current.value.eval point) ≤ 1 :=
        (previous.trans (budget index)).trans unitBudget
      have smallTaylor : normSq (1 - root * current.value.eval point) ≤ 1 / (8 * coefficient) :=
        (previous.trans (budget index)).trans taylorBudget
      have smallResidual : normSq (1 - source.eval point * (current.value.eval point) ^ degree.value) ≤ 1 / 16 := by
        have original : Gaussian.Basic.Canonical.normSq
            (1 - source.eval point * (current.value.eval point) ^ degree.value) ≤ 1 / 16 := by
          rw [← current.residual_eq point]
          exact (current.residualBound point inside).trans current.bound_sixteenth
        simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original
      have valueEq : (model.refinePower inverse inverse_eq (index + 1)).value.eval point =
          current.value.eval point * (1 + inverse * (1 - source.eval point *
            (current.value.eval point) ^ degree.value)) := by
        change (current.stepPower inverse inverse_eq).value.eval point = _
        rw [current.stepPower_value inverse inverse_eq, Basic.DensePolynomial.eval_mul,
          Basic.DensePolynomial.eval_add, Basic.DensePolynomial.eval_constant,
          Basic.DensePolynomial.eval_scale, current.residual_eq point]
      rw [valueEq]
      have single := correction_mismatch_bound degree.value inverse inverseBalance polynomial polynomial_eq
        coefficient coefficient_eq rootErrorNonnegative rootResidual smallResidual smallUnit smallTaylor
      have divided := Field.divide_mono previous (by decide : (0 : Coordinate) < 4)
      have noiseHalf : 32 * normSq inverse * rootError = (64 * normSq inverse * rootError) / 2 := by
        apply Fraction.Field.mul_right_cancel_of_ne (c := (2 : Coordinate)) (by decide)
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]
        ring1
      have splitQuarter (left right : Coordinate) : (left + right) / 4 = left / 4 + right / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
      have noiseQuarter : (64 * normSq inverse * rootError) / 4 +
          (64 * normSq inverse * rootError) / 2 ≤ 64 * normSq inverse * rootError := by
        apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Coordinate)) ?_ (by decide)
        have multiplied : ((64 * normSq inverse * rootError) / 4 +
            (64 * normSq inverse * rootError) / 2) * 4 = 3 * (64 * normSq inverse * rootError) := by
          calc
            _ = ((64 * normSq inverse * rootError) / 4) * 4 +
              (((64 * normSq inverse * rootError) / 2) * 2) * 2 := by ring1
            _ = (64 * normSq inverse * rootError) + (64 * normSq inverse * rootError) * 2 := by
              rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide),
                Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]
            _ = _ := by ring1
        exact multiplied.trans_le ((Arithmetic.mul_le_mul_of_nonneg_right_direct
          (by decide : (3 : Coordinate) ≤ 4) noiseNonnegative).trans_eq (Fraction.Field.mul_comm _ _))
      calc
        _ ≤ normSq (1 - root * current.value.eval point) / 4 + 32 * normSq inverse * rootError := single
        _ ≤ (quarterRadius initialBound index +
              64 * normSq inverse * rootError) / 4 + 32 * normSq inverse * rootError :=
          Arithmetic.add_le_add_direct divided (Basic.le_refl _)
        _ = quarterRadius initialBound (index + 1) +
            ((64 * normSq inverse * rootError) / 4 + (64 * normSq inverse * rootError) / 2) := by
          rw [noiseHalf, splitQuarter, quarterNext]
          ring1
        _ ≤ _ := Arithmetic.add_le_add_direct (Basic.le_refl _) noiseQuarter

/-- The same finite alignment comparison bounds error against the supplied original root reading's reciprocal. -/
theorem refine_inverse_error (model : InverseRootPolynomial.Model source box degree)
    (inverse : Gaussian) (inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree)
    (polynomial : Polynomial) (polynomial_eq : polynomial = mismatchPolynomial degree.value inverse)
    (coefficient : Coordinate) (coefficient_eq : coefficient =
      Box.Taylor.denseTaylorRemainderBound polynomial InverseRootPolynomial.Power.residualBox)
    (point : Gaussian) (inside : box.Contains point) (root : Gaussian) (rootNonzero : root ≠ 0)
    {initialBound rootError : Coordinate} (rootErrorNonnegative : 0 ≤ rootError)
    (rootResidual : normSq (root ^ degree.value - source.eval point) ≤ rootError * normSq (source.eval point))
    (initial : normSq (1 - root * model.value.eval point) ≤ initialBound)
    (unitBudget : initialBound + 64 * normSq inverse * rootError ≤ 1)
    (taylorBudget : initialBound + 64 * normSq inverse * rootError ≤ 1 / (8 * coefficient)) (index : Nat) :
    normSq ((model.refinePower inverse inverse_eq index).value.eval point - root⁻¹) ≤
      (quarterRadius initialBound index +
        64 * normSq inverse * rootError) / normSq root := by
  apply (Field.le_div_iff_pos (Gaussian.Norm.Basic.normSq_pos rootNonzero)).mpr
  rw [← normSq_mul]
  have identity : ((model.refinePower inverse inverse_eq index).value.eval point - root⁻¹) * root =
      -(1 - root * (model.refinePower inverse inverse_eq index).value.eval point) := by
    calc
      _ = root * (model.refinePower inverse inverse_eq index).value.eval point - root * root⁻¹ := by ring1
      _ = _ := by rw [Gaussian.Basic.Canonical.mul_inv_cancel root rootNonzero]; ring1
  rw [identity, normSq_neg]
  exact refine_mismatch_bound model inverse inverse_eq polynomial polynomial_eq coefficient coefficient_eq
    point inside root rootErrorNonnegative rootResidual initial unitBudget taylorBudget index

end Model

set_option genInjectivity false in
/-- Defining equalities and positivity laws for `MismatchConstants`. -/
structure MismatchConstantsLaws (degree : Nat.Positive.RootDegree) (inverse : Gaussian)
    (polynomial : Polynomial) (coefficient allowance : Coordinate) : Prop where
  /-- Exact identity of the saved inverse degree scalar. -/
  inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree
  /-- Exact identity of the saved mismatch polynomial. -/
  polynomial_eq : polynomial = mismatchPolynomial degree.value inverse
  /-- Exact identity of the saved Taylor remainder coefficient. -/
  coefficient_eq : coefficient = Box.Taylor.denseTaylorRemainderBound
    polynomial InverseRootPolynomial.Power.residualBox
  /-- Strict positivity of the saved Taylor remainder coefficient. -/
  coefficient_positive : 0 < coefficient
  /-- Exact defining identity of the saved mismatch allowance. -/
  allowance_eq : allowance = min 1 (1 / (8 * coefficient))
  /-- Strict positivity of the saved mismatch allowance. -/
  allowance_positive : 0 < allowance

set_option genInjectivity false in
/-- The actual inverse degree, mismatch polynomial, Taylor coefficient and paid positive allowance.

These original finite values are retained in a nominal record.
Their preparation is independent of a leaf, query, denominator or stage,
so one original value can be supplied to all subsequent leaf preparations.
-/
structure MismatchConstants (degree : Nat.Positive.RootDegree) : Type where
  /-- Saved original inverse degree scalar. -/
  inverse : Gaussian
  /-- Actual saved mismatch polynomial for the degree and inverse. -/
  polynomial : Polynomial
  /-- Retained original finite Taylor remainder coefficient. -/
  coefficient : Coordinate
  /-- Retained common positive mismatch allowance. -/
  allowance : Coordinate
  /-- Defining equalities and positivity laws for all four saved mismatch values. -/
  laws : MismatchConstantsLaws degree inverse polynomial coefficient allowance

namespace MismatchConstants

/-- Exact identity of the saved inverse degree scalar. -/
theorem inverse_eq {degree : Nat.Positive.RootDegree} (constants : MismatchConstants degree) :
    constants.inverse = InverseRootPolynomial.Power.inverse degree :=
  constants.laws.inverse_eq

/-- Exact identity of the saved mismatch polynomial. -/
theorem polynomial_eq {degree : Nat.Positive.RootDegree} (constants : MismatchConstants degree) :
    constants.polynomial = mismatchPolynomial degree.value constants.inverse :=
  constants.laws.polynomial_eq

/-- Exact identity of the saved Taylor remainder coefficient. -/
theorem coefficient_eq {degree : Nat.Positive.RootDegree} (constants : MismatchConstants degree) :
    constants.coefficient = Box.Taylor.denseTaylorRemainderBound
      constants.polynomial InverseRootPolynomial.Power.residualBox :=
  constants.laws.coefficient_eq

/-- Strict positivity of the saved Taylor remainder coefficient. -/
theorem coefficient_positive {degree : Nat.Positive.RootDegree} (constants : MismatchConstants degree) :
    0 < constants.coefficient :=
  constants.laws.coefficient_positive

/-- Exact defining identity of the saved mismatch allowance. -/
theorem allowance_eq {degree : Nat.Positive.RootDegree} (constants : MismatchConstants degree) :
    constants.allowance = min 1 (1 / (8 * constants.coefficient)) :=
  constants.laws.allowance_eq

/-- Strict positivity of the saved mismatch allowance. -/
theorem allowance_positive {degree : Nat.Positive.RootDegree} (constants : MismatchConstants degree) :
    0 < constants.allowance :=
  constants.laws.allowance_positive

end MismatchConstants

/-- Prepare the same four original mismatch values before any leaf/query callbacks. -/
def prepareMismatchConstants (degree : Nat.Positive.RootDegree) : MismatchConstants degree := by
  let inverse := InverseRootPolynomial.Power.inverse degree
  let polynomial := mismatchPolynomial degree.value inverse
  let coefficient := Box.Taylor.denseTaylorRemainderBound polynomial
    InverseRootPolynomial.Power.residualBox
  have coefficientPositive : 0 < coefficient := Box.Taylor.denseTaylorRemainderBound_pos _ _
  let allowance := min 1 (1 / (8 * coefficient))
  have allowancePositive : 0 < allowance := Basic.lt_min (by decide)
    (Field.div_pos_direct (by decide) (Arithmetic.mul_pos_direct (by decide) coefficientPositive))
  exact ⟨inverse, polynomial, coefficient, allowance, ⟨rfl, rfl, rfl, coefficientPositive, rfl, allowancePositive⟩⟩

end Purelib.Riemann.Normalization.InverseRootComparison.Power
