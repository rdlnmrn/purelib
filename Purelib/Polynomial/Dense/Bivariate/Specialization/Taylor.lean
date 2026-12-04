module

public import Purelib.Polynomial.Dense.Bivariate.Specialization
public import Purelib.Polynomial.Dense.Bivariate.Derivative
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
public import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Horner
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Uniform Horner bounds on original specialized fibres

The original parameter coefficient budgets bound each step of the finite
spatial Horner jet over the common fibre box. Monotonicity transfers the same
value, slope and Taylor ceilings to every original specialization.
-/

namespace Purelib.Polynomial.Dense.Bivariate.Specialization

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Taylor (HornerTaylorNormBounds)
open Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Dense.Gaussian.Bounds.Box.Taylor

/-- The same Horner update read at an upper bound for the coefficient quadrance. -/
private def stepBound (radiusSq : Rational) (bounds : HornerTaylorNormBounds) (coefficient : Rational) :
    HornerTaylorNormBounds where
  value := 2 * (bounds.value * radiusSq + coefficient)
  slope := 2 * (bounds.slope * radiusSq + bounds.value)
  remainder := 2 * (bounds.slope + radiusSq * bounds.remainder)

/-- The three actual spatial Horner bounds are dominated by the parameter-bound fold. -/
private theorem fold_upper (coefficients : List CoefficientPolynomial)
    {parameterBox fibreBox : Box} {parameter : Canonical} (inside : parameterBox.Contains parameter)
    (reading cap : HornerTaylorNormBounds)
    (lower : reading.value ≤ cap.value ∧ reading.slope ≤ cap.slope ∧ reading.remainder ≤ cap.remainder) :
    let actual := (coefficients.map (fun coefficient => coefficient.eval parameter)).foldl
      (HornerTaylorNormBounds.step fibreBox.normSqBound) reading
    let upper := coefficients.foldl (fun previous coefficient =>
      stepBound fibreBox.normSqBound previous (denseEvalNormBound coefficient parameterBox)) cap
    actual.value ≤ upper.value ∧ actual.slope ≤ upper.slope ∧ actual.remainder ≤ upper.remainder := by
  induction coefficients generalizing reading cap with
  | nil => exact lower
  | cons coefficient rest induct =>
    refine induct _ _ ⟨?_, ?_, ?_⟩
    · exact Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_right_direct lower.1 fibreBox.normSqBound_nonneg)
          (normSq_eval_le_denseEvalNormBound coefficient inside)) (by decide +kernel)
    · exact Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_right_direct lower.2.1 fibreBox.normSqBound_nonneg)
          lower.1) (by decide +kernel)
    · exact Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct lower.2.1
          (Arithmetic.mul_le_mul_of_nonneg_left_direct lower.2.2 fibreBox.normSqBound_nonneg)) (by decide +kernel)

set_option genInjectivity false in
/-- One retained value, slope and Taylor envelope for the exact specialised Horner programs. -/
public structure TaylorBounds (family : Basic.DenseBivariate Canonical) (parameterBox fibreBox : Box) where
  /-- The one computed spatial Horner envelope. -/
  bounds : HornerTaylorNormBounds
  /-- Every exact specialization has the same three common upper bounds. -/
  upper : ∀ {parameter : Canonical}, parameterBox.Contains parameter →
    let actual := denseHornerTaylorNormBounds (atInner parameter family) fibreBox
    actual.value ≤ bounds.value ∧ actual.slope ≤ bounds.slope ∧ actual.remainder ≤ bounds.remainder

constructive_injectivity TaylorBounds

/-- Compute the common spatial Horner envelope over all exact parameter readings in the displayed box. -/
public def prepareTaylorBounds (family : Basic.DenseBivariate Canonical) (parameterBox fibreBox : Box) :
    TaylorBounds family parameterBox fibreBox :=
  ⟨family.coeffs.foldl (fun previous coefficient =>
      stepBound fibreBox.normSqBound previous (denseEvalNormBound coefficient parameterBox)) ⟨0, 0, 0⟩,
    fun inside => fold_upper family.coeffs inside _ _ ⟨le_rfl, le_rfl, le_rfl⟩⟩

/-- The common positive Taylor ceiling bounds the existing enlarged per-fibre Horner remainder. -/
public theorem TaylorBounds.remainder_upper {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
    (prepared : TaylorBounds family parameterBox fibreBox) {parameter : Canonical}
    (inside : parameterBox.Contains parameter) :
    denseTaylorRemainderBound (atInner parameter family) fibreBox ≤ max 1 prepared.bounds.remainder :=
  Fraction.Order.Basic.max_le (Fraction.Order.Basic.le_max_left _ _)
    ((prepared.upper inside).2.2.trans (Fraction.Order.Basic.le_max_right _ _))

/-- The value component of the retained Taylor jet is the ordinary value Horner bound. -/
private theorem value_eq (coefficients : List Canonical) (radius : Rational)
    (value : Purelib.Polynomial.Bounds.Horner) (jet : HornerTaylorNormBounds) (same : value.value = jet.value) :
    (coefficients.foldl (Dense.Gaussian.Bounds.Horner.step radius) value).value =
      (coefficients.foldl (HornerTaylorNormBounds.step radius) jet).value := by
  induction coefficients generalizing value jet with
  | nil => exact same
  | cons head tail induct =>
    apply induct
    change 2 * (value.value * radius + Norm.Basic.normSq head) =
      2 * (jet.value * radius + Norm.Basic.normSq head)
    rw [same]

/-- One retained spatial value ceiling bounds every original specialization's evaluation quadrance. -/
public theorem TaylorBounds.value_upper {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
    (prepared : TaylorBounds family parameterBox fibreBox) {parameter point : Canonical}
    (parameterInside : parameterBox.Contains parameter) (pointInside : fibreBox.Contains point) :
    Norm.Basic.normSq ((atInner parameter family).eval point) ≤ prepared.bounds.value := by
  have estimate := normSq_eval_le_denseEvalNormBound (atInner parameter family) pointInside
  have same : denseEvalNormBound (atInner parameter family) fibreBox =
      (denseHornerTaylorNormBounds (atInner parameter family) fibreBox).value :=
    value_eq (atInner parameter family).coeffs fibreBox.normSqBound ⟨0, 0⟩ ⟨0, 0, 0⟩ rfl
  rw [same] at estimate
  exact estimate.trans (prepared.upper parameterInside).1

/-- The outer derivative's retained envelope supplies a common positive derivative-value ceiling for every fibre. -/
public theorem TaylorBounds.derivative_upper {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
    (prepared : TaylorBounds (Derivative.outer family) parameterBox fibreBox) {parameter point : Canonical}
    (parameterInside : parameterBox.Contains parameter) (pointInside : fibreBox.Contains point) :
    Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative (atInner parameter family)).eval point) ≤
      max 1 prepared.bounds.value := by
  have upper := prepared.value_upper parameterInside pointInside
  rw [eval_atInner, Derivative.eval_outer] at upper
  exact upper.trans (Fraction.Order.Basic.le_max_right _ _)

/-- Compute a common capped Newton radius from the shared Taylor ceiling and a derivative margin. -/
public def TaylorBounds.radiusForMargin {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
    (prepared : TaylorBounds family parameterBox fibreBox) (margin cap : Rational) : Rational :=
  min cap (Bounds.AccuracyRadius.accuracyRadius (margin / (72 * max 1 prepared.bounds.remainder)))

/-- A positive margin and cap make the original common radius positive. -/
public theorem TaylorBounds.radiusForMargin_positive
    {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
    (prepared : TaylorBounds family parameterBox fibreBox) {margin cap : Rational}
    (marginPositive : 0 < margin) (capPositive : 0 < cap) : 0 < prepared.radiusForMargin margin cap :=
  Fraction.Order.Basic.lt_min capPositive (Bounds.AccuracyRadius.accuracyRadius_pos
    (Field.div_pos_direct marginPositive (Arithmetic.mul_pos_direct (by decide +kernel)
      ((show (0 : Rational) < 1 by decide +kernel).trans_le (Fraction.Order.Basic.le_max_left _ _)))))

/-- The chosen common radius satisfies the original supplied cap. -/
public theorem TaylorBounds.radiusForMargin_le_cap
    {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
    (prepared : TaylorBounds family parameterBox fibreBox) (margin cap : Rational) :
    prepared.radiusForMargin margin cap ≤ cap :=
  Fraction.Order.Basic.min_le_left _ _

/-- The same common radius pays the doubled Taylor request at every original specialized fibre. -/
public theorem TaylorBounds.radiusForMargin_paid
    {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
    (prepared : TaylorBounds family parameterBox fibreBox) {margin cap : Rational}
    (marginPositive : 0 < margin) (capPositive : 0 < cap) {parameter : Canonical}
    (inside : parameterBox.Contains parameter) :
    2 * (36 * denseTaylorRemainderBound (atInner parameter family) fibreBox *
      (prepared.radiusForMargin margin cap) ^ 2) ≤ margin := by
  let coefficient := max 1 prepared.bounds.remainder
  have coefficientPositive : 0 < coefficient :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (Fraction.Order.Basic.le_max_left _ _)
  have denominatorPositive := Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 72)
    coefficientPositive
  let budget := margin / (72 * coefficient)
  have budgetPositive := Field.div_pos_direct marginPositive denominatorPositive
  let r := prepared.radiusForMargin margin cap
  have rPositive := prepared.radiusForMargin_positive marginPositive capPositive
  have ordered : r ≤ Bounds.AccuracyRadius.accuracyRadius budget := Fraction.Order.Basic.min_le_right _ _
  have radiusBound := (Arithmetic.pow_le_pow_direct rPositive.le ordered 2).trans_lt
    (Bounds.AccuracyRadius.accuracyRadius_sq_lt budgetPositive)
  have paid := (Field.lt_div_iff_pos denominatorPositive).mp radiusBound
  have squareNonnegative := Arithmetic.sq_nonneg_direct r
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (prepared.remainder_upper inside)
        (by decide +kernel : (0 : Rational) ≤ 36))
      squareNonnegative) (by decide +kernel : (0 : Rational) ≤ 2)
  exact scaled.trans ((show 2 * (36 * coefficient * r ^ 2) = r ^ 2 * (72 * coefficient) by ring1).le.trans paid.le)

end Purelib.Polynomial.Dense.Bivariate.Specialization
