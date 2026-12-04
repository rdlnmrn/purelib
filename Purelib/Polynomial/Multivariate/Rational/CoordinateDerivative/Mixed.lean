module

public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
-- Read the original derivative's canonical term construction.
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! # Commutation of the original mixed coordinate derivatives -/

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

/-- Differentiating one original term in either coordinate order gives the same term. -/
private theorem derivative_commute : ∀ {arity : Nat} (monomial : Monomial arity) (coefficient : Rational)
    (first last : Fin arity),
    ((⟨monomial, coefficient⟩ : Term Rational arity).coordinateDerivative first).coordinateDerivative last =
      ((⟨monomial, coefficient⟩ : Term Rational arity).coordinateDerivative last).coordinateDerivative first
  | 0, _, _, first, _ => Fin.elim0 first
  | n + 1, .cons degree tail, coefficient, first, last => by
    revert last
    refine Fin.cases ?_ (fun first => ?_) first
    · intro last
      refine Fin.cases rfl (fun last => ?_) last
      let lowered := tail.lowerExponent last
      change (⟨.cons (degree - 1) lowered.2, coefficient * (degree : Rational) * (lowered.1 : Rational)⟩ :
        Term Rational (n + 1)) =
        ⟨.cons (degree - 1) lowered.2, coefficient * (lowered.1 : Rational) * (degree : Rational)⟩
      apply congrArg (fun value => (⟨.cons (degree - 1) lowered.2, value⟩ : Term Rational (n + 1)))
      ring1
    · intro last
      refine Fin.cases ?_ (fun last => ?_) last
      · let lowered := tail.lowerExponent first
        change (⟨.cons (degree - 1) lowered.2, coefficient * (lowered.1 : Rational) * (degree : Rational)⟩ :
          Term Rational (n + 1)) =
          ⟨.cons (degree - 1) lowered.2, coefficient * (degree : Rational) * (lowered.1 : Rational)⟩
        apply congrArg (fun value => (⟨.cons (degree - 1) lowered.2, value⟩ : Term Rational (n + 1)))
        ring1
      · exact congrArg (fun term : Term Rational n =>
          (⟨.cons degree term.monomial, term.coefficient⟩ : Term Rational (n + 1)))
          (derivative_commute tail coefficient first last)

/-- Exact mixed partial evaluation commutes on the original polynomial at every rational point.

A differentiated term keeps its original monomial coordinates. The sparse
normalization between the two derivatives preserves the second derivative's
weighted term reading, so the commutation can be checked before that fold.
-/
public theorem Sparse.eval_coordinateDerivative_commute {arity : Nat} (first last : Fin arity)
    (polynomial : Sparse Rational arity) (point : Fin arity → Rational) :
    ((polynomial.coordinateDerivative first).coordinateDerivative last).eval point =
      ((polynomial.coordinateDerivative last).coordinateDerivative first).eval point := by
  have reads (axis : Fin arity) (terms : List (Term Rational arity)) :
      Terms.eval point (terms.map (Term.coordinateDerivative axis)) =
        Terms.weightedSum (fun monomial =>
          let lowered := monomial.lowerExponent axis
          (lowered.1 : Rational) * lowered.2.eval point) terms := by
    rw [Terms.eval_eq_weightedSum]
    apply Terms.weightedSum_map
    intro term
    exact mul_assoc _ _ _
  have twice (first last : Fin arity) :
      ((polynomial.coordinateDerivative first).coordinateDerivative last).eval point =
        Terms.eval point
          ((polynomial.terms.map (Term.coordinateDerivative first)).map (Term.coordinateDerivative last)) := by
    rw [Sparse.eval_coordinateDerivative last, reads, Sparse.coordinateDerivative,
      ← Sparse.weightedSum, Sparse.weightedSum_ofTerms, ← reads]
  rw [twice first last, twice last first, Map.map_map, Map.map_map]
  apply congrArg (Terms.eval point)
  apply Map.map_congr_left
  intro term _
  exact derivative_commute term.monomial term.coefficient first last

end Purelib.Polynomial.Multivariate
