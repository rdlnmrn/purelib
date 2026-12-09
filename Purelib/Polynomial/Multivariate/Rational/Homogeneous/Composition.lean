module

public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Multivariate.Rational.Homogeneous
import Purelib.Polynomial.Multivariate.Composition

/-!
# Homogenizing a sparse composition by an original unit form

The original monomial exponents supply the powers of the composed
coordinates. Powers of the unit form supply the remaining factors
of a common degree.
-/

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)

namespace Terms

/-- Compose every original term with its own padding power of the same unit form. -/
private def composeHomogeneous {arity target : Nat} (coordinates : Fin arity → Sparse Rational target)
    (unit : Sparse Rational target) (degree : Nat) :
    List (Term Rational arity) → Sparse Rational target
  | [] => Sparse.constant 0
  | term :: tail =>
    (Sparse.mul (term.compose coordinates) (unit.pow (degree - term.monomial.totalDegree))).add
      (composeHomogeneous coordinates unit degree tail)

/-- On the unit form's original level, composition reads the unpadded original terms. -/
private theorem eval_composeHomogeneous {arity target : Nat} (coordinates : Fin arity → Sparse Rational target)
    (unit : Sparse Rational target) (degree : Nat) (point : Fin target → Rational)
    (normalized : unit.eval point = 1) (terms : List (Term Rational arity)) :
    (composeHomogeneous coordinates unit degree terms).eval point =
      Terms.eval (fun axis => (coordinates axis).eval point) terms := by
  induction terms with
  | nil => exact Sparse.eval_constant point 0
  | cons first rest ih =>
    change ((Sparse.mul (first.compose coordinates) (unit.pow (degree - first.monomial.totalDegree))).add
        (composeHomogeneous coordinates unit degree rest)).eval point =
      first.eval (fun axis => (coordinates axis).eval point) +
        Terms.eval (fun axis => (coordinates axis).eval point) rest
    rw [Sparse.eval_add, ih, Sparse.eval_mul, Sparse.eval_pow, normalized, one_pow, mul_one, Term.eval_compose]

end Terms

namespace Sparse

/-- Compose a sparse polynomial and supply common-degree padding using the original unit form.

When the requested degree bounds the original term degrees, each
original composed term receives the power missing from that degree.
The composition reads the original polynomial wherever the unit form
evaluates to one.
-/
public def composeHomogeneous {arity target : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → Sparse Rational target) (unit : Sparse Rational target)
    (degree : Nat) : Sparse Rational target :=
  Terms.composeHomogeneous coordinates unit degree polynomial.terms

/-- The padded composition has the exact original reading on the normalized inputs. -/
public theorem eval_composeHomogeneous {arity target : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → Sparse Rational target) (unit : Sparse Rational target)
    (degree : Nat) (point : Fin target → Rational) (normalized : unit.eval point = 1) :
    (polynomial.composeHomogeneous coordinates unit degree).eval point =
      polynomial.eval (fun axis => (coordinates axis).eval point) :=
  Terms.eval_composeHomogeneous coordinates unit degree point normalized polynomial.terms

end Sparse

end Purelib.Polynomial.Multivariate
