module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Dyadic
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Proportional
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Physical word bounds from proportionate retained quotient tables

The physical domain remains the original metric and map domain. Actual
coefficient proportionality proves the original quotient secant is zero,
while positive nonnegative denominator tables bound its genuine values.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Ascending.Rational

/-- Original denominator quadrance certificates and coefficient proportionality derive genuine physical unit bounds.

The supplied bounds concern the actual finite denominator evaluations,
including signed coefficient tables. The actual proportional numerator and
zero secant are derived algebraically, with no variation or defect premise.
-/
theorem unitBounds_proportional_of_denominator (scale : RationalFunction 2) (map : RationalMap)
    (expression : RationalPolynomial) (factor floor upper : Rational)
    (proportional : Coefficientwise.CoefficientwiseEqual expression.numerator
      (Basic.scale factor expression.denominator)) (positive : 0 < floor) (nonnegative : 0 ≤ upper)
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time)
    (denominator : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      floor ≤ (GaussianEvaluation.eval expression.denominator ⟨time, 0⟩).normSq ∧
        (GaussianEvaluation.eval expression.denominator ⟨time, 0⟩).normSq ≤ upper) :
    UnitBounds scale map expression floor 0 (factor ^ 2 * upper) := by
  refine ⟨positive, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _,
    Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) nonnegative, domain, ?_, ?_⟩
  · intro first second firstLower firstUpper secondLower secondUpper
    exact expression.secantBounds_proportional factor proportional _ _ _ positive
      (denominator first firstLower firstUpper).1 (denominator second secondLower secondUpper).1
  · intro time lower upper
    have bounds := denominator time lower upper
    exact expression.valueBounds_proportional factor proportional _ _ _ positive bounds.1 bounds.2

/-- Actual proportional coefficient tables construct the whole-unit physical value and zero-secant certificates.

The original domain evidence retains the same metric and map at every
unit time. All numerical bounds come from the displayed finite denominator
table and its positive constant term; no connection variation is assumed.
-/
theorem unitBounds_proportional (scale : RationalFunction 2) (map : RationalMap)
    (expression : RationalPolynomial) (factor : Rational)
    (proportional : Coefficientwise.CoefficientwiseEqual expression.numerator
      (Basic.scale factor expression.denominator))
    (nonnegative : Nonnegative.CoefficientsNonnegative expression.denominator)
    (positive : 0 < Basic.coefficient expression.denominator 0)
    (domain : ∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time) :
    UnitBounds scale map expression ((Basic.coefficient expression.denominator 0) ^ 2) 0
      (factor ^ 2 * (Evaluation.scalarEval 1 expression.denominator) ^ 2) := by
  refine ⟨(Arithmetic.mul_pos_direct positive positive).trans_eq (by ring1),
    Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, Arithmetic.mul_nonneg_direct
      (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _), domain, ?_, ?_⟩
  · intro first second firstLower firstUpper secondLower secondUpper
    exact expression.secantBounds_proportional_unit factor proportional nonnegative positive first second
      firstLower firstUpper secondLower secondUpper
  · intro time lower upper
    exact expression.valueBounds_proportional_unit factor proportional nonnegative positive time lower upper

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word
