module

public import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Polynomial.Multivariate.Sparse.Coefficients
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-!
# First-coordinate primitives of plane polynomials

Each original coefficient occurrence is divided by one plus its first exponent.
The transformation preserves canonical order, retaining the input polynomial
and box in the resulting polynomial boundary's indices.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational (Box)

namespace Term

/-- Integrate one original coefficient occurrence in the first coordinate. -/
@[expose] def coordinatePrimitive (term : Term Rational 2) : Term Rational 2 :=
  ⟨.cons (term.monomial.exponent 0 + 1) (.cons (term.monomial.exponent 1) .nil),
    term.coefficient / ((term.monomial.exponent 0 + 1 : Nat) : Rational)⟩

/-- The first partial of the constructed term recovers the exact original term. -/
theorem derivative_coordinatePrimitive (term : Term Rational 2) :
    (term.coordinatePrimitive).derivative 0 = term := by
  cases term with
  | mk monomial coefficient =>
    cases monomial with
    | cons first tail =>
      cases tail with
      | cons second tail =>
        cases tail
        change Term.mk (.cons (first + 1 - 1) (.cons second .nil))
          (coefficient / ((first + 1 : Nat) : Rational) * ((first + 1 : Nat) : Rational)) = _
        rewrite [Nat.add_sub_cancel, Field.div_mul_cancel_of_ne _ _
          (Cast.Order.natCast_pos_direct (Nat.zero_lt_succ first)).ne']
        rfl

/-- Raising the first exponent preserves the original lexicographic order. -/
theorem coordinatePrimitive_less (left right : Term Rational 2)
    (smaller : Monomial.Less left.monomial right.monomial) :
    Monomial.Less left.coordinatePrimitive.monomial right.coordinatePrimitive.monomial := by
  have held := Monomial.add_less_add_right smaller (.cons 1 (.cons 0 .nil))
  cases left with
  | mk lm lc =>
    cases lm with
    | cons a atail =>
      cases atail with
      | cons b atail =>
        cases atail
        cases right with
        | mk rm rc =>
          cases rm with
          | cons c ctail =>
            cases ctail with
            | cons d ctail =>
              cases ctail
              exact held

/-- Division by the successor exponent preserves a nonzero coefficient. -/
theorem coordinatePrimitive_nonzero (term : Term Rational 2) (nonzero : term.coefficient ≠ 0) :
    term.coordinatePrimitive.coefficient ≠ 0 := by
  intro zero
  have cancel := Field.div_mul_cancel_of_ne term.coefficient
    ((term.monomial.exponent 0 + 1 : Nat) : Rational)
    (Cast.Order.natCast_pos_direct (Nat.zero_lt_succ (term.monomial.exponent 0))).ne'
  change term.coefficient / ((term.monomial.exponent 0 + 1 : Nat) : Rational) = 0 at zero
  rewrite [zero, Field.zero_mul_direct] at cancel
  exact nonzero cancel.symm

end Term

namespace Terms

/-- The transformed occurrences preserve an original strict lower monomial bound. -/
theorem coordinatePrimitive_above (lower : Term Rational 2) (terms : List (Term Rational 2))
    (above : Above lower.monomial terms) :
    Above lower.coordinatePrimitive.monomial (terms.map Term.coordinatePrimitive) := by
  induction terms with
  | nil => exact True.intro
  | cons first remaining ih =>
    exact ⟨Term.coordinatePrimitive_less lower first above.1, ih above.2⟩

/-- Transforming original canonical terms preserves their order and nonzero coefficients. -/
theorem coordinatePrimitive_canonical (terms : List (Term Rational 2)) (canonical : Canonical terms) :
    Canonical (terms.map Term.coordinatePrimitive) := by
  induction terms with
  | nil => exact True.intro
  | cons first remaining ih =>
    exact ⟨Term.coordinatePrimitive_nonzero first canonical.1,
      coordinatePrimitive_above first remaining canonical.2.1, ih canonical.2.2⟩

end Terms

namespace Sparse

/-- Construct a first-coordinate primitive from every actual original term.

The original coefficient is divided by its positive successor exponent, and
the transformed occurrences retain their original canonical order.
-/
@[expose] def coordinatePrimitive (polynomial : Sparse Rational 2) : Sparse Rational 2 :=
  ⟨polynomial.terms.map Term.coordinatePrimitive,
    Terms.coordinatePrimitive_canonical polynomial.terms polynomial.canonical⟩

/-- The first coordinate partial is exactly the original sparse polynomial. -/
theorem derivative_coordinatePrimitive (polynomial : Sparse Rational 2) :
    derivative 0 polynomial.coordinatePrimitive = polynomial := by
  apply ext_weightedSum
  intro weight
  change weightedSum weight (ofTerms ((polynomial.terms.map Term.coordinatePrimitive).map
    (Term.derivative 0))) = Terms.weightedSum weight polynomial.terms
  rewrite [weightedSum_ofTerms]
  induction polynomial.terms with
  | nil => rfl
  | cons term remaining ih =>
    change (term.coordinatePrimitive.derivative 0).weighted weight +
      Terms.weightedSum weight ((remaining.map Term.coordinatePrimitive).map (Term.derivative 0)) =
      term.weighted weight + Terms.weightedSum weight remaining
    rewrite [Term.derivative_coordinatePrimitive, ih]
    rfl

/-- At every original coordinate point, the first partial reads the original polynomial. -/
theorem eval_derivative_coordinatePrimitive (polynomial : Sparse Rational 2)
    (environment : Fin 2 → Rational) :
    (derivative 0 polynomial.coordinatePrimitive).eval environment = polynomial.eval environment := by
  rewrite [derivative_coordinatePrimitive]
  rfl

/-- Cache the original box's oriented boundary with zero horizontal component and the constructed primitive. -/
@[expose] def coordinatePrimitiveBoundary (box : Box) (polynomial : Sparse Rational 2) :
    Geometry.Rational.Box.PolynomialBoundary box (Sparse.zero : Sparse Rational 2)
      polynomial.coordinatePrimitive :=
  Geometry.Rational.Box.PolynomialBoundary.ofPolynomials box Sparse.zero polynomial.coordinatePrimitive

/-- The original boundary integral is the exact rectangle moment of the original polynomial.

Green's identity consumes the actual cached four sides of the same box. The
constructed first partial is the original sparse polynomial, and the horizontal
component contributes zero curl, including for degenerate boxes.
-/
theorem coordinatePrimitiveBoundary_green (box : Box) (polynomial : Sparse Rational 2) :
    (coordinatePrimitiveBoundary box polynomial).integral = ⟨rectangleIntegral box polynomial, 0⟩ := by
  rewrite [Geometry.Rational.Box.PolynomialBoundary.green, rectangleIntegral_sub,
    derivative_coordinatePrimitive]
  change (⟨rectangleIntegral box polynomial - 0, 0⟩ : Purelib.Data.Gaussian.Basic.Canonical) = _
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Purelib.Data.Gaussian.Basic.Canonical)) (by ring1)

end Sparse

end Purelib.Polynomial.Multivariate
