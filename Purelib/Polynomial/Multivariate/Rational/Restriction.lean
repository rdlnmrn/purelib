module

public import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-!
# Genuine derivatives of the original coordinate restrictions

The existing horizontal and vertical coefficient tables retain the original
sparse term occurrences. Their actual univariate derivatives agree with the
matching original sparse coordinate partials. These are coefficient-calculus
laws on the same original restrictions, without a function-space derivative.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

namespace Term

/-- Differentiating the actual horizontal term restriction reads the original first partial. -/
private theorem horizontal_derivative_eval (ordinate abscissa : Rational) (term : Term Rational 2) :
    GaussianEvaluation.eval (Derivative.derivative (term.horizontal ordinate)) ⟨abscissa, 0⟩ =
      ⟨(term.derivative 0).eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              cases first with
              | zero =>
                  have actual := GaussianEvaluation.eval_eq_of_coefficientwise
                    (Derivative.derivative_constant (coefficient * ordinate ^ second)) (⟨abscissa, 0⟩)
                  change GaussianEvaluation.eval (Derivative.derivative
                    (Basic.constant (coefficient * ordinate ^ second))) ⟨abscissa, 0⟩ = _
                  rewrite [actual]
                  apply Gaussian.Basic.ext
                  · change (0 : Rational) = (coefficient * (0 : Rational)) * (abscissa ^ 0 * (ordinate ^ second * 1))
                    ring1
                  · rfl
              | succ first =>
                  have actual := GaussianEvaluation.eval_eq_of_coefficientwise
                    (Derivative.derivative_monomial_succ first (coefficient * ordinate ^ second)) (⟨abscissa, 0⟩)
                  change GaussianEvaluation.eval (Derivative.derivative
                    (Monomial.monomial (first + 1) (coefficient * ordinate ^ second))) ⟨abscissa, 0⟩ = _
                  rewrite [actual]
                  change GaussianEvaluation.eval
                    (Monomial.monomial first (((first + 1 : Nat) : Rational) * (coefficient * ordinate ^ second)))
                    (Gaussian.RationalEmbedding.ComplexLog.scalar abscissa) = _
                  rewrite [GaussianEvaluation.eval_scalar, Evaluation.scalarEval_monomial]
                  apply Gaussian.Basic.ext
                  · change (((first + 1 : Nat) : Rational) * (coefficient * ordinate ^ second)) * abscissa ^ first =
                      (coefficient * ((first + 1 : Nat) : Rational)) * (abscissa ^ first * (ordinate ^ second * 1))
                    ring1
                  · rfl

/-- Differentiating the actual vertical term restriction reads the original second partial. -/
private theorem vertical_derivative_eval (abscissa ordinate : Rational) (term : Term Rational 2) :
    GaussianEvaluation.eval (Derivative.derivative (term.vertical abscissa)) ⟨ordinate, 0⟩ =
      ⟨(term.derivative 1).eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              cases second with
              | zero =>
                  have actual := GaussianEvaluation.eval_eq_of_coefficientwise
                    (Derivative.derivative_constant (coefficient * abscissa ^ first)) (⟨ordinate, 0⟩)
                  change GaussianEvaluation.eval (Derivative.derivative
                    (Basic.constant (coefficient * abscissa ^ first))) ⟨ordinate, 0⟩ = _
                  rewrite [actual]
                  apply Gaussian.Basic.ext
                  · change (0 : Rational) = (coefficient * (0 : Rational)) * (abscissa ^ first * (ordinate ^ 0 * 1))
                    ring1
                  · rfl
              | succ second =>
                  have actual := GaussianEvaluation.eval_eq_of_coefficientwise
                    (Derivative.derivative_monomial_succ second (coefficient * abscissa ^ first)) (⟨ordinate, 0⟩)
                  change GaussianEvaluation.eval (Derivative.derivative
                    (Monomial.monomial (second + 1) (coefficient * abscissa ^ first))) ⟨ordinate, 0⟩ = _
                  rewrite [actual]
                  change GaussianEvaluation.eval
                    (Monomial.monomial second (((second + 1 : Nat) : Rational) * (coefficient * abscissa ^ first)))
                    (Gaussian.RationalEmbedding.ComplexLog.scalar ordinate) = _
                  rewrite [GaussianEvaluation.eval_scalar, Evaluation.scalarEval_monomial]
                  apply Gaussian.Basic.ext
                  · change (((second + 1 : Nat) : Rational) * (coefficient * abscissa ^ first)) * ordinate ^ second =
                      (coefficient * ((second + 1 : Nat) : Rational)) * (abscissa ^ first * (ordinate ^ second * 1))
                    ring1
                  · rfl

end Term

namespace Terms

/-- The actual horizontal restriction derivative reads the finite sum of the original term partials. -/
private theorem horizontal_derivative_eval (ordinate abscissa : Rational) : ∀ terms : List (Term Rational 2),
    GaussianEvaluation.eval (Derivative.derivative (horizontal ordinate terms)) ⟨abscissa, 0⟩ =
      ⟨partialEval 0 (fun index => if index.val = 0 then abscissa else ordinate) terms, 0⟩
  | [] => rfl
  | first :: remaining => by
      change GaussianEvaluation.eval (Derivative.derivative (Basic.add _ _)) _ = _
      rewrite [GaussianEvaluation.eval_eq_of_coefficientwise (Derivative.derivative_add _ _) ⟨abscissa, 0⟩,
        GaussianEvaluation.eval_add, Term.horizontal_derivative_eval,
        horizontal_derivative_eval ordinate abscissa remaining]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        ring1

/-- The actual vertical restriction derivative reads the finite sum of the original term partials. -/
private theorem vertical_derivative_eval (abscissa ordinate : Rational) : ∀ terms : List (Term Rational 2),
    GaussianEvaluation.eval (Derivative.derivative (vertical abscissa terms)) ⟨ordinate, 0⟩ =
      ⟨partialEval 1 (fun index => if index.val = 0 then abscissa else ordinate) terms, 0⟩
  | [] => rfl
  | first :: remaining => by
      change GaussianEvaluation.eval (Derivative.derivative (Basic.add _ _)) _ = _
      rewrite [GaussianEvaluation.eval_eq_of_coefficientwise (Derivative.derivative_add _ _) ⟨ordinate, 0⟩,
        GaussianEvaluation.eval_add, Term.vertical_derivative_eval,
        vertical_derivative_eval abscissa ordinate remaining]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        ring1

end Terms

namespace Sparse

/-- The genuine univariate derivative of the same horizontal restriction reads the actual original first partial. -/
theorem horizontal_derivative_eval (ordinate abscissa : Rational) (polynomial : Sparse Rational 2) :
    GaussianEvaluation.eval (Derivative.derivative (horizontal ordinate polynomial)) ⟨abscissa, 0⟩ =
      ⟨eval (fun index => if index.val = 0 then abscissa else ordinate) (derivative 0 polynomial), 0⟩ := by
  rewrite [eval_partial]
  exact Terms.horizontal_derivative_eval ordinate abscissa polynomial.terms

/-- The genuine univariate derivative of the same vertical restriction reads the actual original second partial. -/
theorem vertical_derivative_eval (abscissa ordinate : Rational) (polynomial : Sparse Rational 2) :
    GaussianEvaluation.eval (Derivative.derivative (vertical abscissa polynomial)) ⟨ordinate, 0⟩ =
      ⟨eval (fun index => if index.val = 0 then abscissa else ordinate) (derivative 1 polynomial), 0⟩ := by
  rewrite [eval_partial]
  exact Terms.vertical_derivative_eval abscissa ordinate polynomial.terms

end Sparse

end Purelib.Polynomial.Multivariate
