module

public import Purelib.Polynomial.Ascending.Rational.Nonnegative
public import Purelib.Polynomial.Ascending.Rational.Nonnegative.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Whole-interval bounds from nonnegative finite coefficients

The original zero-padded coefficient witnesses bound every actual Horner
reading between its constant term and its value at one on the unit interval.
No table normalization or extremum selection is used.
-/

namespace Purelib.Polynomial.Ascending.Rational.Nonnegative.Evaluation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational

/-- Nonnegative coefficients make the original finite Horner reading monotone on nonnegative arguments. -/
private theorem coefficients_mono (first second : Rational) (nonnegative : 0 ≤ first) (order : first ≤ second) :
    ∀ coefficients : List Rational,
      (∀ degree, 0 ≤ Basic.coefficientCoefficients coefficients degree) →
      Evaluation.scalarEvalCoefficients first coefficients ≤ Evaluation.scalarEvalCoefficients second coefficients
  | [], _ => Order.Basic.le_refl _
  | _ :: tail, coefficientsNonnegative => by
      have tailNonnegative : ∀ degree, 0 ≤ Basic.coefficientCoefficients tail degree :=
        fun degree => coefficientsNonnegative (degree + 1)
      have tailOrder := coefficients_mono first second nonnegative order tail tailNonnegative
      have tailPositive := scalarEvalCoefficients_nonnegative nonnegative tail tailNonnegative
      exact Arithmetic.add_le_add_direct (Order.Basic.le_refl _)
        (Arithmetic.mul_le_mul_direct order tailOrder tailPositive (nonnegative.trans order))

public section

/-- The same nonnegative original polynomial is monotone between any two nonnegative rational arguments. -/
theorem scalarEval_mono {polynomial : Basic.CoefficientPolynomial}
    (coefficients : CoefficientsNonnegative polynomial) (first second : Rational)
    (nonnegative : 0 ≤ first) (order : first ≤ second) :
    Evaluation.scalarEval first polynomial ≤ Evaluation.scalarEval second polynomial :=
  coefficients_mono first second nonnegative order polynomial.coefficients coefficients

/-- The original constant coefficient bounds the actual reading at every nonnegative argument. -/
theorem constant_le_scalarEval {polynomial : Basic.CoefficientPolynomial}
    (coefficients : CoefficientsNonnegative polynomial) (time : Rational) (nonnegative : 0 ≤ time) :
    Basic.coefficient polynomial 0 ≤ Evaluation.scalarEval time polynomial := by
  have lower := scalarEval_mono coefficients 0 time (Order.Basic.le_refl _) nonnegative
  have zero : Evaluation.scalarEval 0 polynomial = Basic.coefficient polynomial 0 := by
    cases polynomial with
    | mk values =>
      cases values with
      | nil => rfl
      | cons head tail =>
        change head + 0 * Evaluation.scalarEvalCoefficients 0 tail = head
        rewrite [Field.zero_mul_direct, _root_.add_zero]
        rfl
  exact zero.symm.trans_le lower

/-- On the unit interval the same retained polynomial lies between its actual constant and actual value at one. -/
theorem unit_bounds {polynomial : Basic.CoefficientPolynomial}
    (coefficients : CoefficientsNonnegative polynomial) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Basic.coefficient polynomial 0 ≤ Evaluation.scalarEval time polynomial ∧
      Evaluation.scalarEval time polynomial ≤ Evaluation.scalarEval 1 polynomial :=
  ⟨constant_le_scalarEval coefficients time lower, scalarEval_mono coefficients time 1 lower upper⟩

end

end Purelib.Polynomial.Ascending.Rational.Nonnegative.Evaluation
