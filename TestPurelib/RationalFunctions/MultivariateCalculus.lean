module

import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Sparse

/-!
# Exact varying two-coordinate rational calculus

The original unordered coefficient occurrences include a combined constant.
Their quotient has two nonconstant coordinates and a nonconstant denominator.
Both first partials and a mixed polynomial partial use the retained tables.
-/

namespace TestPurelib.RationalFunctions.MultivariateCalculus

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original numerator occurrences, including two entries for its constant coefficient. -/
private def numerator : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 1 (.cons 0 .nil), 5⟩,
    ⟨.cons 2 (.cons 0 .nil), 1⟩, ⟨.cons 1 (.cons 1 .nil), 2⟩,
      ⟨.cons 0 (.cons 2 .nil), 3⟩, ⟨.cons 0 (.cons 0 .nil), 6⟩]

/-- The original positive quadratic denominator. -/
private def denominator : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 1⟩, ⟨.cons 0 (.cons 2 .nil), 1⟩]

/-- The actual varying quotient of the retained numerator and denominator. -/
private def expression : RationalFunction 2 := ⟨numerator, denominator⟩

/-- The exact coordinate environment at which the quotient is checked. -/
private def environment (index : Fin 2) : Rational := if index.val = 0 then 1 else 2

/-- The admitted point is in the original denominator domain. -/
example : expression.Defined environment := by decide

/-- The original quotient reads twenty-nine sixths at the admitted point. -/
example : expression.eval environment = 29 / 6 := by decide

/-- The first coordinate derivative includes the actual denominator derivative. -/
example : (expression.derivative 0).eval environment = 2 / 9 := by decide

/-- The second coordinate derivative includes the actual denominator derivative. -/
example : (expression.derivative 1).eval environment = -8 / 9 := by decide

/-- The original mixed coefficient has derivative two in either coordinate order. -/
example : (numerator.derivative 0 |>.derivative 1).eval environment = 2 := by decide

/-- The general exact product rule applies to the two retained nonconstant polynomial owners. -/
example : (Sparse.derivative 1 (Sparse.mul numerator denominator)).eval environment =
    (Sparse.derivative 1 numerator).eval environment * denominator.eval environment +
      numerator.eval environment * (Sparse.derivative 1 denominator).eval environment :=
  Sparse.eval_partial_mul 1 environment numerator denominator

/-- A canceled original coefficient contributes no derivative after canonicalization. -/
example : (Sparse.derivative 0 (Sparse.ofTerms
    [⟨.cons 3 (.cons 1 .nil), (7 : Rational)⟩, ⟨.cons 3 (.cons 1 .nil), -7⟩])).eval environment = 0 :=
  by decide

/-- The two actual coordinate partials commute for the original varying quotient and its retained denominator. -/
example (first second : Fin 2) : ((expression.derivative second).derivative first).eval environment =
    ((expression.derivative first).derivative second).eval environment :=
  RationalFunction.derivative_eval_commute first second environment expression

/-- The original third quotient partial preserves the same inner mixed order after another actual derivative. -/
example (outer first second : Fin 2) :
    (((expression.derivative second).derivative first).derivative outer).eval environment =
      (((expression.derivative first).derivative second).derivative outer).eval environment :=
  RationalFunction.derivative_eval_commute_after outer first second environment expression

/-- The actual rational product's second rule retains the varying quotient and its same denominator domain. -/
example (outer inner : Fin 2) :
    (((RationalFunction.mul expression expression).derivative inner).derivative outer).eval environment =
      ((expression.derivative inner).derivative outer).eval environment * expression.eval environment +
        (expression.derivative inner).eval environment * (expression.derivative outer).eval environment +
      ((expression.derivative outer).eval environment * (expression.derivative inner).eval environment +
        expression.eval environment * ((expression.derivative inner).derivative outer).eval environment) :=
  RationalFunction.derivative_eval_second_mul outer inner environment expression expression (by decide) (by decide)

/-- The actual rational sum's second rule uses both original admitted varying quotient occurrences. -/
example (outer inner : Fin 2) :
    (((RationalFunction.add expression expression).derivative inner).derivative outer).eval environment =
      ((expression.derivative inner).derivative outer).eval environment +
        ((expression.derivative inner).derivative outer).eval environment :=
  RationalFunction.derivative_eval_second_add outer inner environment expression expression (by decide) (by decide)

/-- The actual numerator negation preserves the retained denominator in its ordered second partial. -/
example (outer inner : Fin 2) :
    (((RationalFunction.neg expression).derivative inner).derivative outer).eval environment =
      -((expression.derivative inner).derivative outer).eval environment :=
  RationalFunction.derivative_eval_second_neg outer inner environment expression

/-- The actual difference's second rule consumes the same two original varying quotient domains. -/
example (outer inner : Fin 2) :
    (((RationalFunction.sub expression expression).derivative inner).derivative outer).eval environment =
      ((expression.derivative inner).derivative outer).eval environment -
        ((expression.derivative inner).derivative outer).eval environment :=
  RationalFunction.derivative_eval_second_sub outer inner environment expression expression (by decide) (by decide)

/-- The original varying quotient and denominator partials recover its actual ordered numerator partial. -/
example (outer inner : Fin 2) :
    ((expression.derivative inner).derivative outer).eval environment * denominator.eval environment +
      (expression.derivative inner).eval environment * (denominator.derivative outer).eval environment +
      ((expression.derivative outer).eval environment * (denominator.derivative inner).eval environment +
        expression.eval environment * ((denominator.derivative inner).derivative outer).eval environment) =
      ((numerator.derivative inner).derivative outer).eval environment :=
  RationalFunction.derivative_eval_second_denominator outer inner environment expression (by decide)

/-- The same original varying quotient's actual reciprocal second reading uses its nonzero point witness. -/
example (outer inner : Fin 2) :
    (((RationalFunction.inv expression).derivative inner).derivative outer).eval environment =
      ((expression.derivative outer).eval environment * (expression.derivative inner).eval environment +
        (expression.derivative inner).eval environment * (expression.derivative outer).eval environment -
        expression.eval environment * ((expression.derivative inner).derivative outer).eval environment) /
      (expression.eval environment * expression.eval environment * expression.eval environment) :=
  RationalFunction.derivative_eval_second_inv outer inner environment expression (by decide) (by decide)

/-- Every retained finite power's actual second reading preserves both ordered partials of the same varying quotient. -/
example (outer inner : Fin 2) (exponent : Nat) :
    (((RationalFunction.pow expression exponent).derivative inner).derivative outer).eval environment =
      (exponent : Rational) * ((exponent - 1 : Nat) : Rational) * expression.eval environment ^ (exponent - 2) *
        (expression.derivative outer).eval environment * (expression.derivative inner).eval environment +
      (exponent : Rational) * expression.eval environment ^ (exponent - 1) *
        ((expression.derivative inner).derivative outer).eval environment :=
  RationalFunction.derivative_eval_second_pow outer inner environment expression (by decide) exponent

end TestPurelib.RationalFunctions.MultivariateCalculus
