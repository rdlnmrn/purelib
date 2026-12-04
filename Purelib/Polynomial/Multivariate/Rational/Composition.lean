module

public import Purelib.Polynomial.Multivariate.Composition
public import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Monomial
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual partials of original sparse polynomial compositions

The same original finite coefficient list is composed through the retained
polynomial powers. Genuine sparse power and product differentiation gives
the two-coordinate chain rule on those actual constructed coefficient tables.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)

namespace Term

/-- The actual composed original term obeys the two-coordinate polynomial chain rule. -/
theorem eval_partial_compose (term : Term Rational 2) (coordinates : Fin 2 → Sparse Rational 2)
    (environment : Fin 2 → Rational) (direction : Fin 2) :
    (Sparse.derivative direction (term.compose coordinates)).eval environment =
      (term.derivative 0).eval (fun index => (coordinates index).eval environment) *
          (Sparse.derivative direction (coordinates 0)).eval environment +
        (term.derivative 1).eval (fun index => (coordinates index).eval environment) *
          (Sparse.derivative direction (coordinates 1)).eval environment := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              change (Sparse.derivative direction (Sparse.mul (Sparse.constant coefficient)
                (Sparse.mul (Sparse.pow (coordinates 0) first)
                  (Sparse.mul (Sparse.pow (coordinates 1) second) (Sparse.constant 1))))).eval environment =
                ((coefficient * (first : Rational)) * ((coordinates 0).eval environment ^ (first - 1) *
                    ((coordinates 1).eval environment ^ second * 1))) *
                      (Sparse.derivative direction (coordinates 0)).eval environment +
                  ((coefficient * (second : Rational)) * ((coordinates 0).eval environment ^ first *
                    ((coordinates 1).eval environment ^ (second - 1) * 1))) *
                      (Sparse.derivative direction (coordinates 1)).eval environment
              rewrite [Sparse.eval_partial_mul, Sparse.eval_partial_constant, Sparse.eval_partial_mul,
                Sparse.eval_partial_mul, Sparse.eval_partial_constant,
                Sparse.eval_partial_pow, Sparse.eval_partial_pow]
              simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_pow, Sparse.eval_constant]
              ring1

end Term

namespace Terms

/-- The original ordered term-list composition obeys the same actual polynomial chain rule. -/
theorem eval_partial_compose (terms : List (Term Rational 2)) (coordinates : Fin 2 → Sparse Rational 2)
    (environment : Fin 2 → Rational) (direction : Fin 2) :
    (Sparse.derivative direction (compose coordinates terms)).eval environment =
      partialEval 0 (fun index => (coordinates index).eval environment) terms *
          (Sparse.derivative direction (coordinates 0)).eval environment +
        partialEval 1 (fun index => (coordinates index).eval environment) terms *
          (Sparse.derivative direction (coordinates 1)).eval environment := by
  induction terms with
  | nil =>
      change (Sparse.derivative direction (Sparse.constant 0)).eval environment =
        0 * (Sparse.derivative direction (coordinates 0)).eval environment +
          0 * (Sparse.derivative direction (coordinates 1)).eval environment
      rewrite [Sparse.eval_partial_constant]
      ring1
  | cons term remaining induction =>
      change (Sparse.derivative direction (Sparse.add (term.compose coordinates)
        (compose coordinates remaining))).eval environment =
          ((term.derivative 0).eval (fun index => (coordinates index).eval environment) +
            partialEval 0 (fun index => (coordinates index).eval environment) remaining) *
              (Sparse.derivative direction (coordinates 0)).eval environment +
          ((term.derivative 1).eval (fun index => (coordinates index).eval environment) +
            partialEval 1 (fun index => (coordinates index).eval environment) remaining) *
              (Sparse.derivative direction (coordinates 1)).eval environment
      rewrite [Sparse.eval_partial_add, Term.eval_partial_compose, induction]
      ring1

end Terms

namespace Sparse

/-- Actual polynomial composition partials follow the same original polynomial coordinate banks. -/
theorem eval_partial_compose (input : Sparse Rational 2) (coordinates : Fin 2 → Sparse Rational 2)
    (environment : Fin 2 → Rational) (direction : Fin 2) :
    (derivative direction (input.compose coordinates)).eval environment =
      (derivative 0 input).eval (fun index => (coordinates index).eval environment) *
          (derivative direction (coordinates 0)).eval environment +
        (derivative 1 input).eval (fun index => (coordinates index).eval environment) *
          (derivative direction (coordinates 1)).eval environment := by
  rewrite [eval_partial 0 (fun index => (coordinates index).eval environment) input,
    eval_partial 1 (fun index => (coordinates index).eval environment) input]
  exact Terms.eval_partial_compose input.terms coordinates environment direction

end Sparse

end Purelib.Polynomial.Multivariate
