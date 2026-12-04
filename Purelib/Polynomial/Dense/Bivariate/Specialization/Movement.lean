module

public import Purelib.Polynomial.Dense.Bivariate.Specialization
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Perturbation
import Purelib.Data.Gaussian.List.Proximity
import Purelib.Data.List.Map
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Movement of an original specialised polynomial over two rational boxes

The original parameter coefficient programs have one finite common Lipschitz
ceiling. Substituting that ceiling in the original fibre Horner perturbation
bound controls changes at every displayed pair of parameter readings.
-/

namespace Purelib.Polynomial.Dense.Bivariate.Specialization

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos
  normSq_eval_sub_eval_le_denseLipschitzBound)
open Dense.Gaussian.Bounds.Perturbation.Value

set_option genInjectivity false in
/-- A retained parameter-movement bound on the original polynomial evaluations over the fibre box. -/
public structure Movement (family : Basic.DenseBivariate Canonical) (parameterBox fibreBox : Box) where
  /-- The squared-movement multiplier computed before individual fibre queries. -/
  cost : Rational
  /-- The common multiplier is nonnegative, including stationary coefficient tables. -/
  nonnegative : 0 ≤ cost
  /-- Exact movement of the original fibre polynomial over the common fibre box. -/
  upper : ∀ {source target point : Canonical},
    parameterBox.Contains source → parameterBox.Contains target → fibreBox.Contains point →
    Norm.Basic.normSq ((atInner target family).eval point - (atInner source family).eval point) ≤
      cost * Norm.Basic.normSq (target - source)

constructive_injectivity Movement

/-- Bound every aligned coefficient from the evaluation of the same original finite coefficient list. -/
private theorem coefficients_close
    (coefficients : List Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    {parameterBox : Box} {source target : Canonical} (sourceInside : parameterBox.Contains source)
    (targetInside : parameterBox.Contains target) (cost : Rational)
    (bounds : ∀ coefficient ∈ coefficients, denseLipschitzBound coefficient parameterBox ≤ cost) :
    List.Proximity.CoefficientsClose (coefficients.map (fun coefficient => coefficient.eval target))
      (coefficients.map (fun coefficient => coefficient.eval source)) (cost * Norm.Basic.normSq (target - source)) := by
  induction coefficients with
  | nil => exact True.intro
  | cons head tail tailClose =>
    exact ⟨(normSq_eval_sub_eval_le_denseLipschitzBound head targetInside sourceInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (bounds head (List.Mem.head _))
        (Norm.Basic.normSq_nonneg _)),
      tailClose (fun coefficient member => bounds coefficient (List.Mem.tail _ member))⟩

/-- Compute the common movement cost from the original coefficient programs and both retained boxes. -/
public def prepareMovement (family : Basic.DenseBivariate Canonical) (parameterBox fibreBox : Box) :
    Movement family parameterBox fibreBox := by
  let coefficientCosts := family.coeffs.map (fun coefficient => denseLipschitzBound coefficient parameterBox)
  let coefficientCost := Data.Rat.List.Maximum.nonnegativeMaximum coefficientCosts
  have nonnegative := Data.Rat.List.Maximum.nonnegativeMaximum_nonneg coefficientCosts
  let cost := hornerPerturbationBudget family.coeffs.length coefficientCost fibreBox.normSqBound
  refine ⟨cost, hornerPerturbationBudget_nonneg _ nonnegative fibreBox.normSqBound_nonneg, ?_⟩
  intro source target point sourceInside targetInside pointInside
  have bounds (coefficient) (member : coefficient ∈ family.coeffs) :
      denseLipschitzBound coefficient parameterBox ≤ coefficientCost :=
    Data.Rat.List.Maximum.le_nonnegativeMaximum_of_mem
      (Data.List.Map.mem_map.mpr ⟨coefficient, member, rfl⟩)
  have close := coefficients_close family.coeffs sourceInside targetInside coefficientCost bounds
  have controlled := Dense.Gaussian.Bounds.Box.Perturbation.normSq_evalCoeffs_sub_le_onBox
    _ _ _ (Arithmetic.mul_nonneg_direct nonnegative (Norm.Basic.normSq_nonneg (target - source)))
    fibreBox pointInside close
  change Norm.Basic.normSq ((atInner target family).eval point - (atInner source family).eval point) ≤
    hornerPerturbationBudget (family.coeffs.map (fun coefficient => coefficient.eval target)).length
      (coefficientCost * Norm.Basic.normSq (target - source)) fibreBox.normSqBound at controlled
  rw [Data.List.Map.length_map, Fraction.Field.mul_comm coefficientCost,
    hornerPerturbationBudget_scale, Fraction.Field.mul_comm] at controlled
  exact controlled

namespace Movement

variable {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}

/-- Compute a squared parameter step from the same retained multiplier and a positive boundary floor. -/
@[expose] public def stepSq (movement : Movement family parameterBox fibreBox) (floor : Rational) : Rational :=
  min 1 (floor / (movement.cost + 1))

/-- A positive boundary floor pays a positive movement request. -/
public theorem stepSq_positive (movement : Movement family parameterBox fibreBox)
    {floor : Rational} (positive : 0 < floor) : 0 < movement.stepSq floor :=
  Fraction.Order.Basic.lt_min (by decide +kernel) (Fraction.Order.Field.div_pos_direct positive
    (Arithmetic.add_pos_of_nonneg_of_pos_direct movement.nonnegative (by decide +kernel)))

/-- A displacement within the computed step pays strictly less than the original boundary floor. -/
public theorem stepSq_paid (movement : Movement family parameterBox fibreBox)
    {floor distance : Rational} (positive : 0 < floor) (small : distance ≤ movement.stepSq floor) :
    movement.cost * distance < floor :=
  (Arithmetic.mul_le_mul_of_nonneg_left_direct small movement.nonnegative).trans_lt
    (Fraction.Order.Field.mul_min_one_div_lt movement.nonnegative positive)

end Movement

end Purelib.Polynomial.Dense.Bivariate.Specialization
