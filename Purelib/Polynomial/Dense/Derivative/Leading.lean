module

public import Purelib.Polynomial.Dense.Derivative
import Purelib.Algebra.NatCast
import Purelib.Tactic.Ring

/-! # Leading contributions to the scalar derivative Horner fold -/

namespace Purelib.Polynomial.Dense.Derivative

open Purelib.Algebra.Field

variable {K : Type*} [ExplicitField K]

/-- The derivative of the seed monomial at its original degree, including the constant case. -/
@[expose] public def monomialSlope (point : K) : Nat → K
  | 0 => 0
  | degree + 1 => ((degree + 1 : Nat) : K) * point ^ degree

/-- A successor seed monomial advances by one differentiated Horner shift. -/
private theorem monomialSlope_succ (point : K) (degree : Nat) :
    monomialSlope point (degree + 1) = point ^ degree + point * monomialSlope point degree := by
  cases degree with
  | zero =>
      change ((1 : Nat) : K) * point ^ 0 = point ^ 0 + point * 0
      rewrite [Nat.cast_one]
      ring1
  | succ degree =>
      change ((degree + 1 + 1 : Nat) : K) * point ^ (degree + 1) =
        point ^ (degree + 1) + point * (((degree + 1 : Nat) : K) * point ^ degree)
      rewrite [Purelib.Algebra.NatCast.add (degree + 1) 1, Nat.cast_one, pow_succ]
      ring1

/-- Ordinary scalar Horner differentiation retains both initial seed contributions.

The original zero-initialized derivative remains a separate summand.
This identity needs no division by the evaluation point.
-/
private theorem derivativeFold_seed (point : K) :
    ∀ (coefficients : List K) (value tangent : K),
      (coefficients.foldl (evalDerivativeStep point) (value, tangent)).2 =
        tangent * point ^ coefficients.length + value * monomialSlope point coefficients.length +
          (evalDerivativeCoeffs point coefficients).2
  | [], value, tangent => by
      change tangent = tangent * point ^ 0 + value * 0 + 0
      rewrite [pow_zero]
      ring1
  | coefficient :: remaining, value, tangent => by
      have base : (evalDerivativeCoeffs point (coefficient :: remaining)).2 =
          (remaining.foldl (evalDerivativeStep point) (coefficient, 0)).2 := by
        unfold evalDerivativeCoeffs
        rewrite [List.foldl_cons, evalDerivativeStep, zero_mul, zero_add, zero_add]
        rfl
      rewrite [List.foldl_cons, evalDerivativeStep,
        derivativeFold_seed point remaining (value * point + coefficient) (tangent * point + value),
        List.length_cons, base, derivativeFold_seed point remaining coefficient 0, monomialSlope_succ, pow_succ]
      ring1

/-- The derivative of a prepended descending coefficient adds its actual leading monomial slope. -/
public theorem evalDerivativeCoeffs_cons (point coefficient : K) (remaining : List K) :
    (evalDerivativeCoeffs point (coefficient :: remaining)).2 =
      coefficient * monomialSlope point remaining.length +
        (evalDerivativeCoeffs point remaining).2 := by
  have seed := derivativeFold_seed point remaining coefficient 0
  rewrite [zero_mul, zero_add] at seed
  unfold evalDerivativeCoeffs
  rewrite [List.foldl_cons, evalDerivativeStep, zero_mul, zero_add, zero_add]
  exact seed

end Purelib.Polynomial.Dense.Derivative
