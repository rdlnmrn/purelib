module

public import Purelib.Polynomial.Ascending.Gaussian.InverseSquareRoot
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Tactic.Ring

/-! # Finite coefficient variations of normalized inverse roots

A supplied radicand variation determines the exact first-order change in
the normalized inverse-root table. The changing normalization contributes
the constant variation of the radicand at either derivative order.
-/

public section

namespace Purelib.Polynomial.Ascending.Gaussian.InverseSquareRoot

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Gaussian.Arithmetic
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient EqualBelow)

/-- Compute the first-order change of a normalized inverse-root table.

For original constant `l`, original table `H` and radicand variation `D`,
the result represents `H (D(0) - D H²) / (2 l)`.
-/
@[expose] def tangent (radicand jet variation : CoefficientPolynomial) : CoefficientPolynomial :=
  let residual := add (Basic.constant (coefficient variation 0)) (scale (-1) (product variation jet))
  scale (2 * coefficient radicand 0)⁻¹ (mul jet residual)

/-- The actual first-order variation of the finite inverse-root product. -/
@[expose] def productTangent (radicand jet variation jetTangent : CoefficientPolynomial) : CoefficientPolynomial :=
  add (product variation jet) (scale 2 (mul (mul radicand jet) jetTangent))

/-- The terms of the second product derivative that use only the retained table and its first tangent. -/
private def secondProductTerms (radicand jet variation radicandSecond jetTangent : CoefficientPolynomial) :
    CoefficientPolynomial :=
  add (product radicandSecond jet)
    (add (scale 4 (mul (mul variation jet) jetTangent)) (scale 2 (product radicand jetTangent)))

/-- Compute the second variation of a normalized inverse-root coefficient table.

The supplied tangent is read directly in the terms already known from the
first derivative. The second variation of the normalizing constant is the
constant coefficient of the supplied second radicand derivative.
-/
def secondVariation (radicand jet variation radicandSecond jetTangent : CoefficientPolynomial) :
    CoefficientPolynomial :=
  let terms := secondProductTerms radicand jet variation radicandSecond jetTangent
  let residual := add (Basic.constant (coefficient radicandSecond 0)) (scale (-1) terms)
  scale (2 * coefficient radicand 0)⁻¹ (mul jet residual)

/-- The second product derivative of the radicand times the square of its retained inverse-root table. -/
def productSecondVariation (radicand jet variation radicandSecond jetTangent jetSecond : CoefficientPolynomial) :
    CoefficientPolynomial :=
  add (secondProductTerms radicand jet variation radicandSecond jetTangent)
    (scale 2 (mul (mul radicand jet) jetSecond))

/-- Read the four terms of the second product variation at the same input. -/
theorem productSecondVariation_eval (radicand jet variation radicandSecond jetTangent jetSecond : CoefficientPolynomial)
    (point : Canonical) :
    Evaluation.eval (productSecondVariation radicand jet variation radicandSecond jetTangent jetSecond) point =
      Evaluation.eval radicandSecond point * Evaluation.eval jet point * Evaluation.eval jet point +
        (4 * (Evaluation.eval variation point * Evaluation.eval jet point * Evaluation.eval jetTangent point) +
          2 * (Evaluation.eval radicand point * Evaluation.eval jetTangent point *
            Evaluation.eval jetTangent point)) +
        2 * (Evaluation.eval radicand point * Evaluation.eval jet point * Evaluation.eval jetSecond point) := by
  unfold productSecondVariation secondProductTerms product
  simp only [Evaluation.eval_add, Evaluation.eval_mul, Evaluation.eval_scale, -eq_self, -iff_self]
  rfl

/-- The constant coefficient of a product is the product of its constants. -/
private theorem product_zero_coefficient (left right : CoefficientPolynomial) :
    coefficient (mul left right) 0 = coefficient left 0 * coefficient right 0 := by
  rewrite [coefficient_mul, Prefix.prefixSum_succ, Prefix.prefixSum_zero, Nat.sub_zero]
  exact Purelib.Data.Gaussian.Basic.add_zero _

/-- A constant left factor scales each coefficient. -/
private theorem constant_mul_coefficient (value : Canonical) (polynomial : CoefficientPolynomial)
    (degree : Nat) : coefficient (mul (Basic.constant value) polynomial) degree =
      value * coefficient polynomial degree := by
  change coefficient (mul ⟨[value]⟩ polynomial) degree = _
  rewrite [mul_cons, coefficient_add, coefficient_scale]
  cases degree with
  | zero =>
      rewrite [coefficient_shift_zero]
      exact Purelib.Data.Gaussian.Basic.add_zero _
  | succ degree =>
      rewrite [coefficient_shift_succ]
      exact Purelib.Data.Gaussian.Basic.add_zero _

/-- Multiplying by the same right table preserves agreement through the given degree. -/
private theorem mul_equalBelow {count : Nat} {left right : CoefficientPolynomial}
    (same : EqualBelow count left right) (factor : CoefficientPolynomial) :
    EqualBelow count (mul left factor) (mul right factor) := by
  intro degree below
  rewrite [coefficient_mul, coefficient_mul]
  apply Prefix.prefixSum_congr
  intro index inside
  rewrite [same index (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ inside) below)]
  rfl

/-- The moving normalized table has zero constant variation. -/
theorem Specification.tangent_coefficient_zero {radicand jet : CoefficientPolynomial} {order : Nat}
    (specification : Specification radicand order jet) (variation : CoefficientPolynomial) :
    coefficient (tangent radicand jet variation) 0 = 0 := by
  unfold tangent product
  rewrite [coefficient_scale, product_zero_coefficient, coefficient_add, coefficient_scale,
    product_zero_coefficient, product_zero_coefficient, specification.2.1]
  change (2 * coefficient radicand 0)⁻¹ * (1 * (coefficient variation 0 +
    -1 * (coefficient variation 0 * 1 * 1))) = 0
  ring1

/-- Removing the leading normalization leaves the ordinary inverse-root coefficient variation.

The scalar leading variation and the normalized table variation combine
into the exact finite coefficient of `-H (D H²) / (2 l)`.
-/
theorem tangent_coefficient_unnormalized (radicand jet variation : CoefficientPolynomial) (degree : Nat) :
    coefficient (tangent radicand jet variation) degree -
        (coefficient variation 0 / (2 * coefficient radicand 0)) * coefficient jet degree =
      -(2 * coefficient radicand 0)⁻¹ * coefficient (mul jet (product variation jet)) degree := by
  unfold tangent
  rewrite [coefficient_scale, coefficient_mul_add_right, coefficient_mul_comm jet (Basic.constant _),
    constant_mul_coefficient, coefficient_mul_comm jet (scale _ _), coefficient_mul_scale_left,
    coefficient_mul_comm (product variation jet) jet, ExplicitField.div_eq_mul_inv]
  ring1

/-- Restore the scalar normalization in a product variation from its known lower derivative terms.

The coefficient of the remaining variation is twice the original radicand
times the original retained table. Its finite square product identifies the
scalar inverse used by the correction.
-/
private theorem productVariation_truncation {radicand jet : CoefficientPolynomial} {order : Nat}
    (specification : Specification radicand order jet) (nonzero : coefficient radicand 0 ≠ 0)
    (terms : CoefficientPolynomial) (target : Canonical) :
    let residual := add (Basic.constant target) (scale (-1) terms)
    let variation := scale (2 * coefficient radicand 0)⁻¹ (mul jet residual)
    EqualBelow (order + 1) (add terms (scale 2 (mul (mul radicand jet) variation))) (Basic.constant target) := by
  dsimp only
  intro degree below
  let residual := add (Basic.constant target) (scale (-1) terms)
  let normalizer := 2 * coefficient radicand 0
  have normalizerNonzero : normalizer ≠ 0 :=
    ExplicitField.mul_ne_zero (by decide +kernel : (2 : Canonical) ≠ 0) nonzero
  have inverse : normalizer⁻¹ * normalizer = 1 := by
    rewrite [Purelib.Data.Gaussian.Field.inv_eq]
    exact Purelib.Data.Gaussian.Field.inv_mul normalizer normalizerNonzero
  have multiplied := mul_equalBelow specification.product_truncation residual degree below
  rewrite [constant_mul_coefficient] at multiplied
  have scaled : coefficient (mul (mul radicand jet) (scale normalizer⁻¹ (mul jet residual))) degree =
      normalizer⁻¹ * (coefficient radicand 0 * coefficient residual degree) := by
    rw [coefficient_mul_comm (mul radicand jet), coefficient_mul_scale_left, coefficient_mul_comm
      (mul jet residual), ← coefficient_mul_assoc]
    exact congrArg (normalizer⁻¹ * ·) multiplied
  change coefficient (add terms (scale 2 (mul (mul radicand jet)
    (scale normalizer⁻¹ (mul jet residual))))) degree = coefficient (Basic.constant target) degree
  rewrite [coefficient_add, coefficient_scale, scaled]
  calc
    _ = coefficient terms degree + (normalizer⁻¹ * normalizer) * coefficient residual degree := by
      unfold normalizer
      ring1
    _ = _ := by
      rewrite [inverse, Purelib.Data.Gaussian.Basic.one_mul]
      unfold residual
      rewrite [coefficient_add, coefficient_scale]
      ring1

/-- The same retained inverse-root table and its computed tangent satisfy the linearized normalization.

Every coefficient below the first omitted degree is the corresponding
coefficient of the moving normalizing constant. The original nonzero
constant permits the sole scalar division.
-/
theorem Specification.productTangent_truncation {radicand jet : CoefficientPolynomial} {order : Nat}
    (specification : Specification radicand order jet) (nonzero : coefficient radicand 0 ≠ 0)
    (variation : CoefficientPolynomial) :
    EqualBelow (order + 1) (productTangent radicand jet variation (tangent radicand jet variation))
      (Basic.constant (coefficient variation 0)) :=
  productVariation_truncation specification nonzero (product variation jet) (coefficient variation 0)

/-- The restored second product variation agrees with the second derivative of the normalizing constant.

The same retained inverse-root table restores the second derivative after
accounting for the first tangent terms. The equality holds through the
original finite truncation order.
-/
theorem Specification.productSecondVariation_truncation {radicand jet : CoefficientPolynomial} {order : Nat}
    (specification : Specification radicand order jet) (nonzero : coefficient radicand 0 ≠ 0)
    (variation radicandSecond : CoefficientPolynomial) :
    let jetTangent := tangent radicand jet variation
    let jetSecond := secondVariation radicand jet variation radicandSecond jetTangent
    EqualBelow (order + 1) (productSecondVariation radicand jet variation radicandSecond jetTangent jetSecond)
      (Basic.constant (coefficient radicandSecond 0)) :=
  productVariation_truncation specification nonzero
    (secondProductTerms radicand jet variation radicandSecond (tangent radicand jet variation))
    (coefficient radicandSecond 0)

/-- The second variation of the unit constant in the normalized table vanishes. -/
theorem Specification.secondVariation_coefficient_zero {radicand jet : CoefficientPolynomial} {order : Nat}
    (specification : Specification radicand order jet) (variation radicandSecond : CoefficientPolynomial) :
    coefficient (secondVariation radicand jet variation radicandSecond (tangent radicand jet variation)) 0 = 0 := by
  let jetTangent := tangent radicand jet variation
  have tangentZero : coefficient jetTangent 0 = 0 := specification.tangent_coefficient_zero variation
  have termsZero :
      coefficient (secondProductTerms radicand jet variation radicandSecond jetTangent) 0 =
        coefficient radicandSecond 0 := by
    unfold secondProductTerms product
    rewrite [coefficient_add, coefficient_add, coefficient_scale, coefficient_scale]
    rewrite [product_zero_coefficient, product_zero_coefficient, product_zero_coefficient,
      product_zero_coefficient, product_zero_coefficient, product_zero_coefficient, specification.2.1, tangentZero]
    ring1
  change coefficient (scale (2 * coefficient radicand 0)⁻¹ (mul jet
    (add (Basic.constant (coefficient radicandSecond 0))
      (scale (-1) (secondProductTerms radicand jet variation radicandSecond jetTangent))))) 0 = 0
  rewrite [coefficient_scale, product_zero_coefficient, coefficient_add, coefficient_scale, termsZero]
  change (2 * coefficient radicand 0)⁻¹ * (coefficient jet 0 *
    (coefficient radicandSecond 0 + -1 * coefficient radicandSecond 0)) = 0
  ring1

end Purelib.Polynomial.Ascending.Gaussian.InverseSquareRoot

end
