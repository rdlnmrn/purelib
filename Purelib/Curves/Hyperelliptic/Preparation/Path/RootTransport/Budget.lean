module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Schedule
import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Bivariate.Specialization.Taylor
public import Purelib.RootIsolation.Newton.Restart.Separated.Boundary
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Dense.Evaluation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # One common radius and boundary floor for root-owner continuation

The retained interval enclosure and derivative separation pay a single
restart radius and derivative evaluation ceiling. Their common boundary
floor selects the depth used for all roots on the original affine leg.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Purelib.Polynomial.Dense.Gaussian.GCD (derivative)
open Purelib.RootIsolation.Newton.Restart.Separated.Basic (SeparatedRestartInput)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}

set_option genInjectivity false in
/-- Positivity, Taylor-quarter, derivative-ceiling and boundary-floor laws for `RootStepBudget`. -/
public structure RootStepBudgetLaws (bounds : data.RootBounds)
    (radius derivativeBound floor : Rational) : Prop where
  /-- The common Newton radius is positive. -/
  radiusPositive : 0 < radius
  /-- Twice the common radius fits the original unit coordinate padding. -/
  radiusSmall : 2 * radius < 1
  /-- The original per-fibre Taylor error uses at most a quarter of the derivative separation margin. -/
  taylorQuarterPaid : ∀ {parameter : Rational}, interval.Contains parameter →
    2 * (36 * denseTaylorRemainderBound (data.polynomialAt parameter) bounds.fibreBox * radius ^ 2) ≤
      bounds.separation.threshold / 4
  /-- The derivative upper bound is strictly positive. -/
  derivativePositive : 0 < derivativeBound
  /-- The original evaluation at each point of the same fibre box pays the common derivative ceiling. -/
  derivativeUpper : ∀ {parameter : Rational} {point : Canonical}, interval.Contains parameter →
    bounds.fibreBox.Contains point → normSq ((derivative (data.polynomialAt parameter)).eval point) ≤ derivativeBound
  /-- The boundary floor uses exactly the shared separation margin, radius and derivative ceiling. -/
  floor_eq : floor = SeparatedRestartInput.boundaryFloor bounds.separation.threshold radius derivativeBound
  /-- The charged restart boundary floor is strictly positive. -/
  floorPositive : 0 < floor

set_option genInjectivity false in
/-- A shared paid root-step budget on one retained regular affine enclosure.

The common Taylor payment uses a quarter of the derivative margin so
the same radius also pays later pairwise root separation. The computed
boundary floor is the one the original restarted owners supply.
-/
public structure RootStepBudget (bounds : data.RootBounds) where
  /-- The retained movement of the original fibre polynomial over the same fibre box. -/
  movement : Specialization.Movement family bounds.parameterBox bounds.fibreBox
  /-- The computed positive radius used for every recentered owner on the interval. -/
  radius : Rational
  /-- The common upper bound for the derivative's original fibre evaluations. -/
  derivativeBound : Rational
  /-- The retained boundary floor used to pay the entire original dyadic chain. -/
  floor : Rational
  /-- Positivity, Taylor-quarter, derivative-ceiling and boundary-floor laws for this budget. -/
  laws : RootStepBudgetLaws bounds radius derivativeBound floor

constructive_injectivity RootStepBudget

namespace RootStepBudget

variable {bounds : data.RootBounds}

/-- The common Newton radius is positive. -/
public theorem radiusPositive (budget : RootStepBudget bounds) : 0 < budget.radius :=
  budget.laws.radiusPositive

/-- Twice the common radius fits the original unit coordinate padding. -/
public theorem radiusSmall (budget : RootStepBudget bounds) : 2 * budget.radius < 1 :=
  budget.laws.radiusSmall

/-- The original per-fibre Taylor error uses at most a quarter of the derivative separation margin. -/
public theorem taylorQuarterPaid (budget : RootStepBudget bounds) {parameter : Rational}
    (inside : interval.Contains parameter) :
    2 * (36 * denseTaylorRemainderBound (data.polynomialAt parameter) bounds.fibreBox * budget.radius ^ 2) ≤
      bounds.separation.threshold / 4 :=
  budget.laws.taylorQuarterPaid inside

/-- The derivative upper bound is strictly positive. -/
public theorem derivativePositive (budget : RootStepBudget bounds) : 0 < budget.derivativeBound :=
  budget.laws.derivativePositive

/-- The original evaluation at each point of the same fibre box pays the common derivative ceiling. -/
public theorem derivativeUpper (budget : RootStepBudget bounds) {parameter : Rational} {point : Canonical}
    (inside : interval.Contains parameter) (pointInside : bounds.fibreBox.Contains point) :
    normSq ((derivative (data.polynomialAt parameter)).eval point) ≤ budget.derivativeBound :=
  budget.laws.derivativeUpper inside pointInside

/-- The boundary floor uses exactly the shared separation margin, radius and derivative ceiling. -/
public theorem floor_eq (budget : RootStepBudget bounds) :
    budget.floor =
      SeparatedRestartInput.boundaryFloor bounds.separation.threshold budget.radius budget.derivativeBound :=
  budget.laws.floor_eq

/-- The charged restart boundary floor is strictly positive. -/
public theorem floorPositive (budget : RootStepBudget bounds) : 0 < budget.floor :=
  budget.laws.floorPositive

/-- Compute the common restart data once from the original regular interval enclosure. -/
public def build (bounds : data.RootBounds) : RootStepBudget bounds := by
  let movement := Specialization.prepareMovement family bounds.parameterBox bounds.fibreBox
  let taylor := Specialization.prepareTaylorBounds family bounds.parameterBox bounds.fibreBox
  let derivativeBounds := Specialization.prepareTaylorBounds (Derivative.outer family) bounds.parameterBox
    bounds.fibreBox
  let cap : Rational := 1 / 8
  let quarterMargin := bounds.separation.threshold / 4
  have quarterPositive : 0 < quarterMargin := Field.div_pos_direct bounds.separation.positive (by decide +kernel)
  have capPositive : 0 < cap := by decide +kernel
  let radius := taylor.radiusForMargin quarterMargin cap
  have radiusPositive := taylor.radiusForMargin_positive quarterPositive capPositive
  have radiusSmall : 2 * radius < 1 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (taylor.radiusForMargin_le_cap quarterMargin cap)
      (show (0 : Rational) ≤ 2 by decide +kernel)).trans_lt (by decide +kernel)
  let derivativeBound := max 1 derivativeBounds.bounds.value
  have derivativePositive : 0 < derivativeBound :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (Fraction.Order.Basic.le_max_left _ _)
  let floor := SeparatedRestartInput.boundaryFloor bounds.separation.threshold radius derivativeBound
  exact
    { movement := movement
      radius := radius
      derivativeBound := derivativeBound
      floor := floor
      laws :=
        { radiusPositive := radiusPositive
          radiusSmall := radiusSmall
          taylorQuarterPaid := fun {_} inside =>
            taylor.radiusForMargin_paid quarterPositive capPositive (bounds.parameterInside inside)
          derivativePositive := derivativePositive
          derivativeUpper := fun {_ _} inside pointInside =>
            derivativeBounds.derivative_upper (bounds.parameterInside inside) pointInside
          floor_eq := rfl
          floorPositive := SeparatedRestartInput.boundaryFloor_positive bounds.separation.positive radiusPositive
            derivativePositive } }

/-- The retained stronger error payment pays the actual original per-fibre restart. -/
public theorem taylorPaid (budget : RootStepBudget bounds) {parameter : Rational}
    (inside : interval.Contains parameter) :
    2 * (36 * denseTaylorRemainderBound (data.polynomialAt parameter) bounds.fibreBox * budget.radius ^ 2) ≤
      (bounds.atParameter inside).margin := by
  rw [bounds.atParameter_margin inside]
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct (show (1 / 4 : Rational) ≤ 1 by decide +kernel)
    bounds.separation.positive.le
  exact (budget.taylorQuarterPaid inside).trans (upper.trans_eq (Fraction.Field.mul_one_direct _))

/-- Select the finite endpoint chain paid by this exact shared boundary floor and movement cost. -/
public def schedule (budget : RootStepBudget bounds) : RootSchedule bounds budget.movement budget.floor :=
  RootSchedule.build budget.movement budget.floor budget.floorPositive

end RootStepBudget

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
