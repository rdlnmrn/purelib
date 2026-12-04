module

public import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum

/-!
# Coordinate differentiation of finite sparse polynomials

The index determines which exponent to lower. The original exponent scales
its coefficient, and canonicalization removes zero terms.
-/

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)

namespace Monomial

/-- Return the original exponent at the coordinate and lower that exponent by one. -/
@[expose] public def lowerExponent : {arity : Nat} → Fin arity → Monomial arity → Nat × Monomial arity
  | 0, direction, _ => Fin.elim0 direction
  | _ + 1, direction, .cons exponent tail =>
      Fin.cases (exponent, .cons (exponent - 1) tail) (fun index =>
        let lowered := lowerExponent index tail
        (lowered.1, .cons exponent lowered.2)) direction

end Monomial

namespace Term

/-- Scale by the original coordinate exponent and lower that exponent in the monomial. -/
@[expose] public def coordinateDerivative {arity : Nat} (direction : Fin arity)
    (term : Term Rational arity) : Term Rational arity :=
  let lowered := term.monomial.lowerExponent direction
  ⟨lowered.2, term.coefficient * (lowered.1 : Rational)⟩

/-- General differentiation preserves the original plane derivative's coefficient and exponent vector. -/
private theorem coordinateDerivative_plane (direction : Fin 2) (term : Term Rational 2) :
    term.coordinateDerivative direction = term.derivative direction := by
  rcases term with ⟨monomial, coefficient⟩
  cases monomial with
  | cons first tail =>
    cases tail with
    | cons second tail =>
      cases tail
      refine Fin.cases ?_ (fun index => ?_) direction
      · rfl
      · exact Fin.cases (rfl) (fun impossible => Fin.elim0 impossible) index

end Term

namespace Sparse

/-- Differentiate a sparse rational polynomial along an original coordinate.

Each original term contributes its formal partial before finite
canonicalization combines equal monomials and removes zero coefficients.
-/
@[expose] public def coordinateDerivative {arity : Nat} (direction : Fin arity)
    (polynomial : Sparse Rational arity) : Sparse Rational arity :=
  ofTerms (polynomial.terms.map (Term.coordinateDerivative direction))

/-- Evaluate the derivative as the sum of derivatives of the retained original terms. -/
public theorem eval_coordinateDerivative {arity : Nat} (direction : Fin arity)
    (polynomial : Sparse Rational arity) (point : Fin arity → Rational) :
    (polynomial.coordinateDerivative direction).eval point =
      Terms.eval point (polynomial.terms.map (Term.coordinateDerivative direction)) :=
  eval_ofTerms point _

/-- A derivative term's evaluation is its original coefficient times the derivative monomial reading. -/
private theorem eval_derivativeTerms {arity : Nat} (direction : Fin arity) (point : Fin arity → Rational)
    (terms : List (Term Rational arity)) :
    Terms.eval point (terms.map (Term.coordinateDerivative direction)) =
      Terms.weightedSum (fun monomial =>
        let lowered := monomial.lowerExponent direction
        (lowered.1 : Rational) * lowered.2.eval point) terms := by
  rewrite [Terms.eval_eq_weightedSum]
  apply Terms.weightedSum_map
  intro term
  exact mul_assoc _ _ _

/-- Canonicalization preserves the sum of derivatives of the input term list. -/
public theorem eval_coordinateDerivative_ofTerms {arity : Nat} (direction : Fin arity)
    (terms : List (Term Rational arity)) (point : Fin arity → Rational) :
    ((ofTerms terms).coordinateDerivative direction).eval point =
      Terms.eval point (terms.map (Term.coordinateDerivative direction)) := by
  calc
    _ = (ofTerms terms).weightedSum (fun monomial =>
        let lowered := monomial.lowerExponent direction
        (lowered.1 : Rational) * lowered.2.eval point) :=
      (eval_coordinateDerivative direction (ofTerms terms) point).trans (eval_derivativeTerms direction point _)
    _ = _ := (weightedSum_ofTerms _ _).trans (eval_derivativeTerms direction point terms).symm

/-- Two coordinate derivatives preserve the twice-differentiated original term reading. -/
public theorem eval_secondCoordinateDerivative_ofTerms {arity : Nat} (first last : Fin arity)
    (terms : List (Term Rational arity)) (point : Fin arity → Rational) :
    (((ofTerms terms).coordinateDerivative first).coordinateDerivative last).eval point =
      Terms.eval point ((terms.map (Term.coordinateDerivative first)).map (Term.coordinateDerivative last)) := by
  let weight := fun monomial : Monomial arity =>
    let lowered := monomial.lowerExponent last
    (lowered.1 : Rational) * lowered.2.eval point
  let composed := fun monomial : Monomial arity =>
    let lowered := monomial.lowerExponent first
    (lowered.1 : Rational) * weight lowered.2
  have reads (input : List (Term Rational arity)) :
      Terms.weightedSum weight (input.map (Term.coordinateDerivative first)) = Terms.weightedSum composed input := by
    apply Terms.weightedSum_map
    intro term
    exact mul_assoc _ _ _
  calc
    _ = Terms.eval point (((ofTerms terms).coordinateDerivative first).terms.map
        (Term.coordinateDerivative last)) := eval_coordinateDerivative last _ point
    _ = ((ofTerms terms).coordinateDerivative first).weightedSum weight := eval_derivativeTerms last point _
    _ = Terms.weightedSum weight ((ofTerms terms).terms.map (Term.coordinateDerivative first)) :=
      weightedSum_ofTerms weight _
    _ = (ofTerms terms).weightedSum composed := reads _
    _ = Terms.weightedSum composed terms := weightedSum_ofTerms composed _
    _ = Terms.weightedSum weight (terms.map (Term.coordinateDerivative first)) := (reads terms).symm
    _ = _ := (eval_derivativeTerms last point _).symm

/-- Evaluate an ordered pair of coordinate derivatives using the original retained terms. -/
public theorem eval_secondCoordinateDerivative {arity : Nat} (first last : Fin arity)
    (polynomial : Sparse Rational arity) (point : Fin arity → Rational) :
    ((polynomial.coordinateDerivative first).coordinateDerivative last).eval point =
      Terms.eval point ((polynomial.terms.map (Term.coordinateDerivative first)).map
        (Term.coordinateDerivative last)) :=
  eval_coordinateDerivative_ofTerms last (polynomial.terms.map (Term.coordinateDerivative first)) point

/-- On plane polynomials the construction equals the original two-coordinate derivative. -/
public theorem coordinateDerivative_plane (direction : Fin 2) (polynomial : Sparse Rational 2) :
    polynomial.coordinateDerivative direction = polynomial.derivative direction := by
  unfold coordinateDerivative derivative
  apply congrArg ofTerms
  induction polynomial.terms with
  | nil => rfl
  | cons first remaining induction =>
    exact congrArg₂ List.cons (Term.coordinateDerivative_plane direction first) induction

end Sparse

end Purelib.Polynomial.Multivariate
