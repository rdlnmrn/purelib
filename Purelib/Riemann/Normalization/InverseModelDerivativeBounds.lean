module
import Purelib.Polynomial.Dense.Power
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.ClearedValue
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Coefficients
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation

import Purelib.Polynomial.Dense.Derivative
public import Purelib.Riemann.Comparison.PrimitiveEdgeComparison
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Nat.Positive (RootDegree)

public section

namespace Purelib.Riemann.Normalization.InverseModelDerivativeBounds

/-!
# Derivative bounds independent of the inverse-model refinement index

The derivative of the Newton correction contracts its inherited derivative
term by the small residual. The forcing term uses only the fixed derivative
of the curve polynomial and the clearance's uniform inverse-model ceiling.
Thus polynomial degree growth does not force a larger spatial error budget.
All differentiation and identity checks concern finite coefficient lists.
-/

open Purelib.Data.Gaussian in
/-- The canonical Gaussian squared norm of a natural power equals the same power of the original squared norm. -/
private theorem canonicalNormSqPow (source :
  Basic.Canonical) (exponent : Nat) :
    Basic.Canonical.normSq (source ^ exponent) = Basic.Canonical.normSq source ^ exponent := by
  simpa only [Norm.Basic.normSq_eq_canonical] using Power.normSq_pow source exponent

end Purelib.Riemann.Normalization.InverseModelDerivativeBounds

section

open Purelib.Riemann.Comparison.PrimitiveEdgeComparison

open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate Gaussian Polynomial Box half correction
  residualStep correction_residual residualStep_contracts Model)

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Derivative (derivative)

section

variable {polynomial : Polynomial} {box : Box}

namespace Purelib.Riemann.Normalization.InverseModelDerivativeBounds.Model

open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Differentiate the retained inverse-root correction step into its residual-weighted inherited derivative and cubic
forcing term.

The identity concerns exact evaluations of the original model and polynomial derivatives, with the original half
coefficient and residual polynomial retained. -/
theorem step_derivative (model : Model polynomial box) (point : Gaussian) :
    (derivative model.step.value).eval point =
      (3 * half) * model.residual.eval point * (derivative model.value).eval point -
        half * (derivative polynomial).eval point * (model.value.eval point) ^ 3 := by
  let formula := (model.value.scale 3 - polynomial * model.value * model.value * model.value).scale half
  have same : (model.step.value - formula).isZero = true := by
    apply NonzeroEvaluation.difference_isZero_of_candidate_evals
    intro sample _
    change (model.value * (constant 1 + model.residual.scale half)).eval sample =
      formula.eval sample
    simp only [formula, eval_mul, eval_add,
      eval_sub, eval_scale,
      eval_constant, model.residual_eq]
    calc
      _ = half * (3 * model.value.eval sample - polynomial.eval sample * model.value.eval sample *
          model.value.eval sample * model.value.eval sample) + (1 - 2 * half) * model.value.eval sample := by ring1
      _ = _ := by rw [show (2 : Gaussian) * half = 1 by decide]; ring1
  rw [Dense.Derivative.eval_derivative_eq_of_sub_isZero same point]
  simp only [formula, Dense.Derivative.eval_derivative_scale, Dense.Derivative.eval_derivative_sub,
    Dense.Derivative.eval_derivative_mul, eval_mul, model.residual_eq]
  ring1

end Purelib.Riemann.Normalization.InverseModelDerivativeBounds.Model

end

namespace Purelib.Riemann.Normalization.InverseModelDerivativeBounds

open Purelib.Data.Rat in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
set_option genInjectivity false in
/-- Pointwise derivative, box-majorant, and uniform refinement-bound equations for `DerivativeBounds`. -/
structure DerivativeBoundsLaws {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    (clearance : RegionClearance polynomial box) (initial : Model polynomial box degree)
    (polynomialDerivative initialDerivative : Polynomial)
    (polynomialUpper initialUpper inverseUpper bound : Fraction.Rational) : Prop where
  /-- The cache agrees pointwise with the exact original polynomial derivative. -/
  polynomialDerivative_eq : ∀ point, polynomialDerivative.eval point = (derivative polynomial).eval point
  /-- The cache agrees pointwise with the exact original model derivative. -/
  initialDerivative_eq : ∀ point, initialDerivative.eval point = (derivative initial.value).eval point
  /-- This majorant equals the dense box evaluation bound of the cached polynomial derivative. -/
  polynomialUpper_eq : polynomialUpper = Bounds.Box.denseEvalNormBound polynomialDerivative box
  /-- This majorant equals the dense box evaluation bound of the cached initial derivative. -/
  initialUpper_eq : initialUpper = Bounds.Box.denseEvalNormBound initialDerivative box
  /-- The inverse majorant equals one plus four divided by the original clearance bound. -/
  inverseUpper_eq : inverseUpper = 1 + 4 / clearance.bound
  /-- The bound retains the original cubic square case and pays the general-power derivative forcing term. -/
  bound_eq : bound = if degree.value = 2 then initialUpper + polynomialUpper * inverseUpper ^ 3 else
    initialUpper + 4 * normSq (InverseRootPolynomial.Power.inverse degree) *
      polynomialUpper * inverseUpper ^ (degree.value + 1)

open Purelib.Data.Rat in
set_option genInjectivity false in
/-- Cached polynomial and initial-model derivatives with a uniform squared-norm bound for every inverse-root refinement
derivative.

The cache retains the exact derivative evaluation equations and box majorants.
Its bound combines those actual majorants with the retained positive degree.
Degree two keeps the original cubic bound; the other powers pay the
forcing term using the same reciprocal-degree scalar. -/
structure DerivativeBounds {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    (clearance : RegionClearance polynomial box) (initial : Model polynomial box degree) where
  /-- The cached derivative polynomial of the original denominator polynomial. -/
  polynomialDerivative : Polynomial
  /-- The cached derivative polynomial of the original initial inverse-root model. -/
  initialDerivative : Polynomial
  /-- The cached box squared-norm majorant for the original polynomial derivative. -/
  polynomialUpper : Fraction.Rational
  /-- The cached box squared-norm majorant for the initial model derivative. -/
  initialUpper : Fraction.Rational
  /-- The cached squared-norm majorant for valid inverse-root model values. -/
  inverseUpper : Fraction.Rational
  /-- The cached uniform squared-norm bound on all refinement derivatives. -/
  bound : Fraction.Rational
  /-- The derivative evaluation, box-majorant, and uniform bound equations. -/
  laws : DerivativeBoundsLaws clearance initial polynomialDerivative initialDerivative
    polynomialUpper initialUpper inverseUpper bound

constructive_injectivity DerivativeBounds

namespace DerivativeBounds

open Purelib.Polynomial in
/-- The cache agrees pointwise with the exact original polynomial derivative. -/
theorem polynomialDerivative_eq {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    {clearance : RegionClearance polynomial box} {initial : Model polynomial box degree}
    (bounds : DerivativeBounds clearance initial) :
    ∀ point, bounds.polynomialDerivative.eval point = (derivative polynomial).eval point :=
  bounds.laws.polynomialDerivative_eq

open Purelib.Polynomial in
/-- The cache agrees pointwise with the exact original model derivative. -/
theorem initialDerivative_eq {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    {clearance : RegionClearance polynomial box} {initial : Model polynomial box degree}
    (bounds : DerivativeBounds clearance initial) :
    ∀ point, bounds.initialDerivative.eval point = (derivative initial.value).eval point :=
  bounds.laws.initialDerivative_eq

open Purelib.Polynomial.Dense.Gaussian in
/-- This majorant equals the dense box evaluation bound of the cached polynomial derivative. -/
theorem polynomialUpper_eq {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    {clearance : RegionClearance polynomial box} {initial : Model polynomial box degree}
    (bounds : DerivativeBounds clearance initial) :
    bounds.polynomialUpper = Bounds.Box.denseEvalNormBound bounds.polynomialDerivative box :=
  bounds.laws.polynomialUpper_eq

open Purelib.Polynomial.Dense.Gaussian in
/-- This majorant equals the dense box evaluation bound of the cached initial derivative. -/
theorem initialUpper_eq {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    {clearance : RegionClearance polynomial box} {initial : Model polynomial box degree}
    (bounds : DerivativeBounds clearance initial) :
    bounds.initialUpper = Bounds.Box.denseEvalNormBound bounds.initialDerivative box :=
  bounds.laws.initialUpper_eq

/-- The inverse majorant equals one plus four divided by the original clearance bound. -/
theorem inverseUpper_eq {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    {clearance : RegionClearance polynomial box} {initial : Model polynomial box degree}
    (bounds : DerivativeBounds clearance initial) :
    bounds.inverseUpper = 1 + 4 / clearance.bound :=
  bounds.laws.inverseUpper_eq

/-- The bound retains the original cubic square case and pays the general-power derivative forcing term. -/
theorem bound_eq {polynomial : Polynomial} {box : Box} {degree : RootDegree}
    {clearance : RegionClearance polynomial box} {initial : Model polynomial box degree}
    (bounds : DerivativeBounds clearance initial) :
    bounds.bound = if degree.value = 2 then bounds.initialUpper + bounds.polynomialUpper * bounds.inverseUpper ^ 3 else
      bounds.initialUpper + 4 * normSq (InverseRootPolynomial.Power.inverse degree) *
        bounds.polynomialUpper * bounds.inverseUpper ^ (degree.value + 1) :=
  bounds.laws.bound_eq

end DerivativeBounds

end Purelib.Riemann.Normalization.InverseModelDerivativeBounds

section

variable {polynomial : Polynomial} {box : Box} {clearance : RegionClearance polynomial box}
  {initial : Model polynomial box}

namespace Purelib.Riemann.Normalization.InverseModelDerivativeBounds.DerivativeBounds

open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Cache the original polynomial and initial-model derivatives, box majorants and uniform refinement derivative bound.
-/
@[expose] def build {degree : RootDegree}
    (clearance : RegionClearance polynomial box) (initial : Model polynomial box degree) :
    DerivativeBounds clearance initial :=
  let polynomialDerivative := derivative polynomial
  let initialDerivative := Derivative.derivativeByCoefficients initial.value
  let polynomialUpper := Bounds.Box.denseEvalNormBound polynomialDerivative box
  let initialUpper := Bounds.Box.denseEvalNormBoundCleared initialDerivative box
  let inverseUpper := 1 + 4 / clearance.bound
  let bound := if degree.value = 2 then initialUpper + polynomialUpper * inverseUpper ^ 3 else
    let inverse := InverseRootPolynomial.Power.inverse degree
    initialUpper + 4 * normSq inverse * polynomialUpper * inverseUpper ^ (degree.value + 1)
  ⟨polynomialDerivative, initialDerivative, polynomialUpper, initialUpper, inverseUpper, bound,
    ⟨fun _ => rfl,
      fun point => congrArg (fun polynomial : Polynomial => polynomial.eval point)
        (Derivative.derivativeByCoefficients_eq initial.value),
      rfl, Bounds.Box.denseEvalNormBoundCleared_eq initialDerivative box, rfl, rfl⟩⟩

end Purelib.Riemann.Normalization.InverseModelDerivativeBounds.DerivativeBounds

section
open Purelib.Polynomial.Dense.Gaussian

namespace Purelib.Riemann.Normalization.InverseModelDerivativeBounds.DerivativeBounds

/-- The cached original polynomial derivative squared-norm majorant is nonnegative. -/
theorem polynomialUpper_nonnegative (bounds : DerivativeBounds clearance initial) : 0 ≤ bounds.polynomialUpper := by
  rw [bounds.polynomialUpper_eq]
  exact (Bounds.Box.denseHornerNormBounds_nonneg _ _).1

/-- The cached initial-model derivative squared-norm majorant is nonnegative. -/
theorem initialUpper_nonnegative (bounds : DerivativeBounds clearance initial) : 0 ≤ bounds.initialUpper := by
  rw [bounds.initialUpper_eq]
  exact (Bounds.Box.denseHornerNormBounds_nonneg _ _).1

end Purelib.Riemann.Normalization.InverseModelDerivativeBounds.DerivativeBounds

end

namespace Purelib.Riemann.Normalization.InverseModelDerivativeBounds.DerivativeBounds

open Purelib.Polynomial in
/-- The retained inverse-model squared-norm majorant is strictly positive. -/
theorem inverseUpper_positive (bounds : DerivativeBounds clearance initial) : 0 < bounds.inverseUpper := by
  rw [bounds.inverseUpper_eq]
  exact (PrimitiveOverlapBounds.build clearance (constant 1)).inverseUpper_positive

open Purelib.Data.Rat in
/-- The cached uniform refinement derivative bound is nonnegative. -/
theorem bound_nonnegative (bounds : DerivativeBounds clearance initial) : 0 ≤ bounds.bound := by
  rw [bounds.bound_eq]
  exact add_nonneg bounds.initialUpper_nonnegative (Arithmetic.mul_nonneg_direct
    bounds.polynomialUpper_nonnegative (Arithmetic.pow_nonneg_direct bounds.inverseUpper_positive.le 3))

/-- The polynomial-derivative forcing majorant is no larger than the retained total derivative bound. -/
theorem forcing_le (bounds : DerivativeBounds clearance initial) : bounds.polynomialUpper * bounds.inverseUpper ^ 3 ≤
  bounds.bound := by
  rw [bounds.bound_eq]
  exact le_add_of_nonneg_left bounds.initialUpper_nonnegative

open Purelib.Polynomial in
/-- Every valid inverse-root model value in the original cleared box satisfies the retained inverse-model majorant. -/
theorem value_le (bounds : DerivativeBounds clearance initial) (model : Model polynomial box)
    {point : Gaussian} (inside : box.Contains point) : normSq (model.value.eval point) ≤ bounds.inverseUpper := by
  rw [bounds.inverseUpper_eq]
  exact (PrimitiveOverlapBounds.build clearance (constant 1)).inverse_norm_le model inside

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Riemann.Normalization in
/-- Every refinement of the original inverse-root model satisfies the same retained derivative squared-norm bound
throughout its box.

The correction derivative splits into inherited and forcing terms; the original residual bound makes their combined
estimate contract within the cached uniform bound. -/
theorem refine_derivative_le (bounds : DerivativeBounds clearance initial) (index : Nat)
    {point : Gaussian} (inside : box.Contains point) :
    normSq ((derivative (initial.refine index).value).eval point) ≤ bounds.bound := by
  induction index with
  | zero =>
      change normSq ((derivative initial.value).eval point) ≤ _
      rw [← bounds.initialDerivative_eq]
      have scalar := Bounds.Box.normSq_eval_le_denseEvalNormBound bounds.initialDerivative inside
      rw [Norm.Basic.normSq_eq_canonical] at scalar
      exact (scalar.trans_eq bounds.initialUpper_eq.symm).trans (by
          rw [bounds.bound_eq]
          exact le_add_of_nonneg_right (Arithmetic.mul_nonneg_direct bounds.polynomialUpper_nonnegative
            (Arithmetic.pow_nonneg_direct bounds.inverseUpper_positive.le 3)))
  | succ index ih =>
      let model := initial.refine index
      have polynomialLe : normSq ((derivative polynomial).eval point) ≤ bounds.polynomialUpper := by
        rw [← bounds.polynomialDerivative_eq]
        have scalar := Bounds.Box.normSq_eval_le_denseEvalNormBound bounds.polynomialDerivative inside
        rw [Norm.Basic.normSq_eq_canonical] at scalar
        exact scalar.trans_eq bounds.polynomialUpper_eq.symm
      have residualLe := (model.residualBound point inside).trans model.bound_sixteenth
      have inherited : normSq ((3 * half) * model.residual.eval point * (derivative model.value).eval
        point) ≤
          (9 / 64 : Fraction.Rational) * bounds.bound := by
        rw [normSq_mul, normSq_mul, show normSq ((3 : Gaussian) * half) = (9 / 4 :
          Fraction.Rational) by decide +kernel]
        exact (Arithmetic.mul_le_mul_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct residualLe (by decide +kernel)) ih
          (normSq_nonneg _) (by decide +kernel)).trans_eq (by
            rw [show (9 / 4 : Fraction.Rational) * (1 / 16) = 9 / 64 by decide +kernel])
      have forcing : normSq (half * (derivative polynomial).eval point * (model.value.eval point) ^ 3)
        ≤
          (1 / 4 : Fraction.Rational) * bounds.bound := by
        rw [normSq_mul, normSq_mul, canonicalNormSqPow,
          show normSq half = (1 / 4 : Fraction.Rational) by decide +kernel]
        calc
          _ ≤ ((1 / 4 : Fraction.Rational) * bounds.polynomialUpper) * bounds.inverseUpper ^ 3 :=
            Arithmetic.mul_le_mul_direct
              (Arithmetic.mul_le_mul_of_nonneg_left_direct polynomialLe (by decide))
              (Arithmetic.pow_le_pow_direct (normSq_nonneg _) (bounds.value_le model
                inside) 3)
              (Arithmetic.pow_nonneg_direct (normSq_nonneg _) 3)
              (Arithmetic.mul_nonneg_direct (by decide) bounds.polynomialUpper_nonnegative)
          _ = (1 / 4 : Fraction.Rational) * (bounds.polynomialUpper * bounds.inverseUpper ^ 3) := by ring1
          _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.forcing_le (by decide)
      change normSq ((derivative model.step.value).eval point) ≤ _
      rw [(Model.step_derivative model)]
      calc
        _ ≤ 2 * (normSq ((3 * half) * model.residual.eval point * (derivative model.value).eval point)
          +
            normSq (half * (derivative polynomial).eval point * (model.value.eval point) ^ 3)) := by
              simpa only [Norm.Basic.normSq_eq_canonical] using Norm.Bounds.normSq_sub_le_two _ _
        _ ≤ 2 * ((9 / 64 : Fraction.Rational) * bounds.bound + (1 / 4 : Fraction.Rational) * bounds.bound) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add inherited forcing) (by decide)
        _ = (2 * (9 / 64 + 1 / 4) : Fraction.Rational) * bounds.bound := by ring1
        _ = (25 / 32 : Fraction.Rational) * bounds.bound := by
          rw [show (2 * (9 / 64 + 1 / 4) : Fraction.Rational) = 25 / 32 by decide +kernel]
        _ ≤ 1 * bounds.bound := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel)
          bounds.bound_nonnegative
        _ = _ := Fraction.Field.one_mul _

end Purelib.Riemann.Normalization.InverseModelDerivativeBounds.DerivativeBounds

end

end

namespace Purelib.Riemann.Normalization.InverseModelDerivativeBounds

open Purelib.Riemann.Normalization.InverseRootPolynomial
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Data.Gaussian.Basic.Canonical

namespace Model

/-- Differentiate the actual positive-power correction with its supplied retained reciprocal degree.

The inherited derivative is multiplied by the same cached residual; the
forcing term uses the original source derivative and the next value power.
-/
theorem stepPower_derivative {polynomial : Polynomial} {box : Box}
    {degree : Nat.Positive.RootDegree} (model : InverseRootPolynomial.Model polynomial box degree)
    (inverse : Gaussian) (inverse_eq : inverse = Power.inverse degree) (point : Gaussian) :
    (derivative (model.stepPower inverse inverse_eq).value).eval point =
      (((degree.value : Gaussian) + 1) * inverse) * model.residual.eval point *
        (derivative model.value).eval point -
      inverse * (derivative polynomial).eval point * (model.value.eval point) ^ (degree.value + 1) := by
  have paid : (degree.value : Gaussian) * inverse = 1 :=
    (congrArg (fun current : Gaussian => (degree.value : Gaussian) * current) inverse_eq).trans
      (Power.inverse_balance degree)
  let formula := (model.value.scale ((degree.value : Gaussian) + 1) -
    polynomial * Dense.Power.power model.value (degree.value + 1)).scale inverse
  have same : ((model.stepPower inverse inverse_eq).value - formula).isZero = true := by
    apply NonzeroEvaluation.difference_isZero_of_candidate_evals
    intro sample _
    rw [model.stepPower_value]
    simp only [formula, eval_mul, eval_add, eval_sub, eval_scale, eval_constant,
      Dense.Power.eval_power, model.residual_eq, pow_succ]
    calc
      _ = inverse * (((degree.value : Gaussian) + 1) * model.value.eval sample -
          polynomial.eval sample * ((model.value.eval sample) ^ degree.value * model.value.eval sample)) +
          model.value.eval sample * (1 - (degree.value : Gaussian) * inverse) := by ring1
      _ = _ := by rw [paid]; ring1
  rw [Dense.Derivative.eval_derivative_eq_of_sub_isZero same point]
  simp only [formula, Dense.Derivative.eval_derivative_scale, Dense.Derivative.eval_derivative_sub,
    Dense.Derivative.eval_derivative_mul, Dense.Power.eval_derivative_power_succ,
    Dense.Power.eval_power, model.residual_eq]
  ring1

/-- Every paid positive-power model has the original clearance-derived value ceiling.

The estimate uses the actual retained residual and the same closed-box
source clearance; it does not choose a branch of the reciprocal power.
-/
theorem power_value_le {polynomial : Polynomial} {box : Box} {degree : Nat.Positive.RootDegree}
    (clearance : RegionClearance polynomial box) (model : InverseRootPolynomial.Model polynomial box degree)
    {point : Gaussian} (inside : box.Contains point) :
    normSq (model.value.eval point) ≤ 1 + 4 / clearance.bound := by
  have elementary : ∀ (value : Coordinate), 0 ≤ value → ∀ degreeArg : Nat.Positive.RootDegree,
      value ≤ 1 + value ^ degreeArg.value := by
    intro value nonnegative degreeArg
    by_cases small : value ≤ 1
    · exact small.trans (le_add_of_nonneg_right (Arithmetic.pow_nonneg_direct nonnegative _))
    · have large : 1 ≤ value := (Fraction.Order.Basic.le_total value 1).resolve_left small
      have powers : ∀ exponent : Nat, 1 ≤ value ^ exponent := by
        intro exponent
        simpa only [one_pow] using Arithmetic.pow_le_pow_direct (by decide : (0 : Coordinate) ≤ 1) large exponent
      cases degreeArg with
      | mk count positive =>
          cases count with
          | zero => exact (Nat.not_lt_zero _ positive).elim
          | succ count =>
              change value ≤ 1 + value ^ (count + 1)
              have below : value ≤ value ^ (count + 1) := by
                rw [pow_succ]
                exact (Fraction.Field.one_mul value).symm.trans_le
                  (Arithmetic.mul_le_mul_of_nonneg_right_direct (powers count) nonnegative)
              exact below.trans (le_add_of_nonneg_left (by decide : (0 : Coordinate) ≤ 1))
  have residual : normSq (model.residual.eval point) ≤ 1 :=
    ((model.residualBound point inside).trans model.bound_small).trans
      ((Power.threshold_le_sixteenth degree).trans (by decide))
  have normalized : normSq (polynomial.eval point * (model.value.eval point) ^ degree.value) ≤ 4 := by
    have reading : polynomial.eval point * (model.value.eval point) ^ degree.value =
        1 - model.residual.eval point := by rw [model.residual_eq]; ring1
    rw [reading]
    calc
      _ ≤ 2 * (normSq (1 : Gaussian) + normSq (model.residual.eval point)) := by
        simpa only [Data.Gaussian.Norm.Basic.normSq_eq_canonical] using
          Data.Gaussian.Norm.Bounds.normSq_sub_le_two (1 : Gaussian) (model.residual.eval point)
      _ ≤ 2 * (1 + 1) := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add (le_of_eq normSq_one) residual) (by decide)
      _ = 4 := by decide
  have powerBound : normSq (model.value.eval point) ^ degree.value ≤ 4 / clearance.bound := by
    apply (Field.le_div_iff_pos clearance.positive).mpr
    calc
      _ = clearance.bound * normSq (model.value.eval point) ^ degree.value := by ring1
      _ ≤ normSq (polynomial.eval point) * normSq (model.value.eval point) ^ degree.value :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (by simpa only [Data.Gaussian.Norm.Basic.normSq_eq_canonical] using clearance.lower point inside)
          (Arithmetic.pow_nonneg_direct (normSq_nonneg _) _)
      _ = normSq (polynomial.eval point * (model.value.eval point) ^ degree.value) := by
        rw [normSq_mul, canonicalNormSqPow]
      _ ≤ 4 := normalized
  exact (elementary _ (normSq_nonneg _) degree).trans
    (add_le_add (Fraction.Order.Basic.le_refl _) powerBound)

end Model

namespace DerivativeBounds

variable {polynomial : Polynomial} {box : Box} {degree : Nat.Positive.RootDegree}
  {clearance : RegionClearance polynomial box} {initial : InverseRootPolynomial.Model polynomial box degree}

/-- Read the same derivative ceiling at the actual supplied inverse-degree value. -/
theorem bound_power_eq (bounds : DerivativeBounds clearance initial) (inverse : Gaussian)
    (inverse_eq : inverse = Power.inverse degree) :
    bounds.bound = bounds.initialUpper +
      4 * normSq inverse * bounds.polynomialUpper * bounds.inverseUpper ^ (degree.value + 1) := by
  rw [bounds.bound_eq]
  split
  · rename_i square
    have inverseHalf := inverse_eq.trans (Power.inverse_square degree square)
    rw [square, inverseHalf]
    have halfNorm : normSq half = (1 / 4 : Coordinate) := by decide
    rw [halfNorm]
    rewrite [show (4 : Coordinate) * (1 / 4) = 1 by decide, Fraction.Field.one_mul]
    exact Eq.refl _
  · exact congrArg (fun current : Gaussian => bounds.initialUpper +
      4 * normSq current * bounds.polynomialUpper * bounds.inverseUpper ^ (degree.value + 1)) inverse_eq.symm

/-- Every positive-power refinement has the same retained derivative ceiling on the original box.

The residual payment contracts the inherited derivative by one quarter;
the fixed source derivative and clearance bound the forcing term. Both
cached derivative polynomials and both original box majorants are reused.
-/
theorem refinePower_derivative_le (bounds : DerivativeBounds clearance initial) (inverse : Gaussian)
    (inverse_eq : inverse = Power.inverse degree) (index : Nat)
    {point : Gaussian} (inside : box.Contains point) :
    normSq ((derivative (initial.refinePower inverse inverse_eq index).value).eval point) ≤ bounds.bound := by
  have polynomialNonnegative : 0 ≤ bounds.polynomialUpper := by
    rw [bounds.polynomialUpper_eq]
    exact (Bounds.Box.denseHornerNormBounds_nonneg _ _).1
  have initialNonnegative : 0 ≤ bounds.initialUpper := by
    rw [bounds.initialUpper_eq]
    exact (Bounds.Box.denseHornerNormBounds_nonneg _ _).1
  have inversePositive : 0 < bounds.inverseUpper := by
    rw [bounds.inverseUpper_eq]
    exact (show (0 : Coordinate) < 1 by decide).trans_le
      (le_add_of_nonneg_right (Field.div_nonneg_direct (by decide) clearance.positive.le))
  have forcingNonnegative : 0 ≤ normSq inverse * bounds.polynomialUpper *
      bounds.inverseUpper ^ (degree.value + 1) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (normSq_nonneg _) polynomialNonnegative)
      (Arithmetic.pow_nonneg_direct inversePositive.le _)
  have forcingPaid : normSq inverse * bounds.polynomialUpper *
      bounds.inverseUpper ^ (degree.value + 1) ≤ bounds.bound / 4 := by
    apply (Field.le_div_iff_pos (by decide : (0 : Coordinate) < 4)).mpr
    rw [bounds.bound_power_eq inverse inverse_eq]
    exact (show (normSq inverse * bounds.polynomialUpper * bounds.inverseUpper ^ (degree.value + 1)) * 4 =
      4 * normSq inverse * bounds.polynomialUpper * bounds.inverseUpper ^ (degree.value + 1) by ring1).trans_le
      (le_add_of_nonneg_left initialNonnegative)
  induction index with
  | zero =>
      change normSq ((derivative initial.value).eval point) ≤ _
      rw [← bounds.initialDerivative_eq]
      have reading := Bounds.Box.normSq_eval_le_denseEvalNormBound bounds.initialDerivative inside
      rw [Data.Gaussian.Norm.Basic.normSq_eq_canonical] at reading
      exact (reading.trans_eq bounds.initialUpper_eq.symm).trans (by
        rw [bounds.bound_power_eq inverse inverse_eq]
        exact le_add_of_nonneg_right
          ((Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 4) forcingNonnegative).trans_eq
            (by ring1)))
  | succ index inductionHypothesis =>
      let model := initial.refinePower inverse inverse_eq index
      have polynomialLe : normSq ((derivative polynomial).eval point) ≤ bounds.polynomialUpper := by
        rw [← bounds.polynomialDerivative_eq]
        have reading := Bounds.Box.normSq_eval_le_denseEvalNormBound bounds.polynomialDerivative inside
        rw [Data.Gaussian.Norm.Basic.normSq_eq_canonical] at reading
        exact reading.trans_eq bounds.polynomialUpper_eq.symm
      have valueLe : normSq (model.value.eval point) ≤ bounds.inverseUpper :=
        (Model.power_value_le clearance model inside).trans_eq bounds.inverseUpper_eq.symm
      have residualLe := (model.residualBound point inside).trans model.bound_small
      have inherited : normSq ((((degree.value : Gaussian) + 1) * inverse) * model.residual.eval point *
          (derivative model.value).eval point) ≤ bounds.bound / 4 := by
        rw [normSq_mul, normSq_mul]
        have residualPaid :=
          (Arithmetic.mul_le_mul_of_nonneg_left_direct residualLe
            (normSq_nonneg (((degree.value : Gaussian) + 1) * inverse))).trans
              (Power.derivative_payment degree inverse inverse_eq)
        exact (Arithmetic.mul_le_mul_direct residualPaid inductionHypothesis (normSq_nonneg _)
          (by decide : (0 : Coordinate) ≤ 1 / 4)).trans_eq (by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.one_mul]
            ring1)
      have forcing : normSq (inverse * (derivative polynomial).eval point *
          (model.value.eval point) ^ (degree.value + 1)) ≤ bounds.bound / 4 := by
        rw [normSq_mul, normSq_mul, canonicalNormSqPow]
        exact (Arithmetic.mul_le_mul_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct polynomialLe (normSq_nonneg _))
          (Arithmetic.pow_le_pow_direct (normSq_nonneg _) valueLe _)
          (Arithmetic.pow_nonneg_direct (normSq_nonneg _) _)
          (Arithmetic.mul_nonneg_direct (normSq_nonneg _) polynomialNonnegative)).trans forcingPaid
      change normSq ((derivative (model.stepPower inverse inverse_eq).value).eval point) ≤ _
      rw [Model.stepPower_derivative model inverse inverse_eq]
      calc
        _ ≤ 2 * (normSq ((((degree.value : Gaussian) + 1) * inverse) * model.residual.eval point *
              (derivative model.value).eval point) +
            normSq (inverse * (derivative polynomial).eval point *
              (model.value.eval point) ^ (degree.value + 1))) := by
          simpa only [Data.Gaussian.Norm.Basic.normSq_eq_canonical] using
            Data.Gaussian.Norm.Bounds.normSq_sub_le_two _ _
        _ ≤ 2 * (bounds.bound / 4 + bounds.bound / 4) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add inherited forcing) (by decide)
        _ = (2 * ((1 / 4 : Coordinate) + 1 / 4)) * bounds.bound := by
          simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
          ring1
        _ = 1 * bounds.bound := congrArg (fun current : Coordinate => current * bounds.bound) (by decide)
        _ = bounds.bound := Fraction.Field.one_mul _

end DerivativeBounds

end Purelib.Riemann.Normalization.InverseModelDerivativeBounds
