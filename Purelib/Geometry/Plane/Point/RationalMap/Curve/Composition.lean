module

public import Purelib.Geometry.Plane.Point.RationalMap.Curve.MatrixAction
public import Purelib.RationalFunctions.Multivariate.Composition

/-!
# Restricted composition tables

The original ordered substitution is evaluated on retained coordinate tables.
Its literal quotient operations assemble value and derivative tables together.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Multivariate
open Purelib.RationalFunctions.Multivariate (RationalFunction)

namespace ExpressionTables

variable {ordinate : Rational}

/-- Construct the tables for a scalar occurring in the original substitution. -/
@[expose] def constant (ordinate : Rational) (value : Rational) :
    ExpressionTables ordinate (RationalFunction.constant value) :=
  ⟨⟨restricted ordinate (Sparse.constant value), rfl,
      Dense.Derivative.derivative (restricted ordinate (Sparse.constant value)), rfl⟩,
    ⟨restricted ordinate (Sparse.constant 1), rfl,
      Dense.Derivative.derivative (restricted ordinate (Sparse.constant 1)), rfl⟩⟩

/-- Retain the numerator and denominator tables in reciprocal order. -/
@[expose] def inv {expression : RationalFunction 2} (tables : ExpressionTables ordinate expression) :
    ExpressionTables ordinate (RationalFunction.inv expression) :=
  ⟨tables.denominator, tables.numerator⟩

/-- Form the original repeated products using the supplied coordinate tables. -/
@[expose] def pow {expression : RationalFunction 2} (tables : ExpressionTables ordinate expression) :
    (exponent : Nat) → ExpressionTables ordinate (RationalFunction.pow expression exponent)
  | 0 => constant ordinate 1
  | exponent + 1 => (pow tables exponent).mul tables

/-- Substitute the original finite monomial exponents using the same coordinate caches. -/
@[expose] def monomial : {arity : Nat} → (monomial : Monomial arity) →
    (coordinates : Fin arity → RationalFunction 2) →
    (∀ index, ExpressionTables ordinate (coordinates index)) →
    ExpressionTables ordinate (monomial.substitute coordinates)
  | 0, .nil, _, _ => constant ordinate 1
  | _ + 1, .cons exponent tail, coordinates, tables =>
      ((tables 0).pow exponent).mul (monomial tail (fun index => coordinates index.succ)
        (fun index => tables index.succ))

/-- Substitute an original coefficient and its monomial with the retained coordinate caches. -/
@[expose] def term {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction 2)
    (tables : ∀ index, ExpressionTables ordinate (coordinates index)) :
    ExpressionTables ordinate (term.substitute coordinates) :=
  (constant ordinate term.coefficient).mul (monomial term.monomial coordinates tables)

/-- Fold the original ordered term occurrences, retaining their literal quotient operations. -/
@[expose] def terms {arity : Nat} (coordinates : Fin arity → RationalFunction 2)
    (tables : ∀ index, ExpressionTables ordinate (coordinates index)) :
    (terms : List (Term Rational arity)) → ExpressionTables ordinate (Terms.substitute coordinates terms)
  | [] => constant ordinate 0
  | first :: tail => (term first coordinates tables).add (terms coordinates tables tail)

/-- Construct the literal composed quotient tables from original terms and coordinate caches.

The numerator and denominator substitutions retain their separate ordered
folds. Their quotient uses the original unreduced cross factors, and every
derivative is assembled by the product and sum rules on the supplied caches.
-/
@[expose] def compose {arity : Nat} (expression : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction 2)
    (tables : ∀ index, ExpressionTables ordinate (coordinates index)) :
    ExpressionTables ordinate (expression.compose coordinates) :=
  (terms coordinates tables expression.numerator.terms).mul
    (terms coordinates tables expression.denominator.terms).inv

end ExpressionTables

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal
