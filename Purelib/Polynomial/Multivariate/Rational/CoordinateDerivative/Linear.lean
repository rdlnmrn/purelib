module

public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum

/-! # Linear readings of an original sparse coordinate derivative -/

namespace Purelib.Polynomial.Multivariate.Sparse

open Purelib.Data.Rat.Fraction (Rational)

/-- The weight on one original monomial given by the designated partial at the original point. -/
private def derivativeWeight {arity : Nat} (direction : Fin arity) (point : Fin arity → Rational)
    (monomial : Monomial arity) : Rational :=
  let lowered := monomial.lowerExponent direction
  (lowered.1 : Rational) * lowered.2.eval point

/-- The formal partial reads the original coefficients with the monomial derivative weight. -/
private theorem derivative_weightedSum {arity : Nat} (direction : Fin arity) (point : Fin arity → Rational)
    (polynomial : Sparse Rational arity) :
    (polynomial.coordinateDerivative direction).eval point =
      polynomial.weightedSum (derivativeWeight direction point) := by
  rw [eval_coordinateDerivative, Terms.eval_eq_weightedSum]
  apply Terms.weightedSum_map
  intro term
  exact mul_assoc _ _ _

/-- The original coordinate partial of a difference is the difference of the two original partials. -/
public theorem eval_coordinateDerivative_sub {arity : Nat} (direction : Fin arity) (point : Fin arity → Rational)
    (left right : Sparse Rational arity) :
    ((left.sub right).coordinateDerivative direction).eval point =
      (left.coordinateDerivative direction).eval point - (right.coordinateDerivative direction).eval point := by
  rw [derivative_weightedSum, derivative_weightedSum, derivative_weightedSum, weightedSum_sub]

/-- A constant multiplier scales the reading of the original coordinate partial. -/
public theorem eval_coordinateDerivative_constant_mul {arity : Nat} (direction : Fin arity)
    (point : Fin arity → Rational) (factor : Rational) (polynomial : Sparse Rational arity) :
    (((constant factor).mul polynomial).coordinateDerivative direction).eval point =
      factor * (polynomial.coordinateDerivative direction).eval point := by
  rw [derivative_weightedSum, derivative_weightedSum, weightedSum_mul, weightedSum_constant]
  apply congrArg (fun value => factor * value)
  apply weightedSum_congr
  intro monomial
  rw [Monomial.zero_add]

end Purelib.Polynomial.Multivariate.Sparse
