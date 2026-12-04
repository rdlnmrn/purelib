module
import Purelib.Algebra.Ring.IntCast
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Dense.Rational.FiniteProduct.Integer

import Mathlib.Algebra.Ring.Defs
import Purelib.Tactic.Ring

open Purelib.Algebra.Field

open Purelib.Polynomial

section
/-!
# Finite integer-polynomial certificates

Integer coefficient lists are stored in ascending degree order.  The
primitive-recursive operations below let a literal finite Bezout identity be
checked by kernel reduction over `Int`, then evaluated in any constructive
explicit field.  This is useful for prime-field exclusions without listing
or searching an ambient carrier.
-/

public section

namespace Purelib.Polynomial.Ascending.Integer.Products

/-- Add a displayed prefix of integer polynomials. -/
@[expose] def sum : Nat → (Nat → List Int) → List Int
  | 0, _ => []
  | count + 1, term =>
    Basic.Certificate.add (Products.sum count term) (term count)

/-- The sum of an empty coefficient-table prefix is the empty zero table. -/
@[simp] theorem sum_zero (term : Nat → List Int) :
    sum 0 term = [] := rfl

/-- Extend a finite polynomial sum by adding its final indexed table. -/
@[simp] theorem sum_succ (count : Nat) (term : Nat → List Int) :
    sum (count + 1) term =
      Basic.Certificate.add (sum count term) (term count) := rfl

/-- Evaluate a primitive-recursive sum directly in the target field. -/
@[expose] def valueSum {K : Type*} [ExplicitField K] :
    Nat → (Nat → K) → K
  | 0, _ => 0
  | count + 1, term => Products.valueSum count term + term count

/-- Evaluation of a finite coefficient-table sum equals the sum of the individual values. -/
theorem eval_sum {K : Type*} [ExplicitField K]
    (count : Nat) (term : Nat → List Int) (value : K) :
    Basic.eval (sum count term) value =
      valueSum count (fun index => Basic.eval (term index) value) := by
  induction count with
  | zero => rfl
  | succ count inductionHypothesis =>
      rw [sum_succ, Basic.eval_add, inductionHypothesis,
        valueSum]

/-- Multiply a displayed prefix of integer polynomials. -/
@[expose] def product : Nat → (Nat → List Int) → List Int
  | 0, _ => [1]
  | count + 1, term =>
    Basic.Certificate.mul (Products.product count term) (term
      count)

/-- The product of an empty coefficient-table prefix is the singleton one table. -/
@[simp] theorem product_zero (term : Nat → List Int) :
    product 0 term = [1] := rfl

/-- Extend a finite polynomial product by multiplying by its final indexed table. -/
@[simp] theorem product_succ (count : Nat)
    (term : Nat → List Int) :
    product (count + 1) term =
      Basic.Certificate.mul (product count term) (term count) := rfl

/-- Evaluate the same primitive-recursive product directly in the target
field. -/
@[expose] def valueProduct {K : Type*} [ExplicitField K] :
    Nat → (Nat → K) → K
  | 0, _ => 1
  | count + 1, term => Products.valueProduct count term * term count

/-- Evaluation of a finite coefficient-table product equals the product of the individual values. -/
theorem eval_product {K : Type*} [ExplicitField K]
    (count : Nat) (term : Nat → List Int) (value : K) :
    Basic.eval (product count term) value =
      valueProduct count (fun index => Basic.eval (term index) value) := by
  induction count with
  | zero =>
      simp only [product_zero, Basic.eval_cons,
        Basic.eval_nil, Int.cast_one,
        mul_zero, add_zero, valueProduct, -eq_self, -iff_self] ; rfl
  | succ count inductionHypothesis =>
      rw [product_succ, Basic.eval_mul, inductionHypothesis]
      rfl

/-- The finite list with one coefficient in the requested degree. -/
@[expose] def Certificate.monomial (degree : Nat) (coefficient :
  Int) : List Int :=
  List.replicate degree 0 ++ [coefficient]

/-- An integer monomial evaluates to its cast coefficient times the argument power. -/
theorem eval_monomial {K : Type*} [ExplicitField K]
    (degree : Nat) (coefficient : Int) (value : K) :
    Basic.eval (Certificate.monomial degree coefficient) value =
      (coefficient : K) * value ^ degree := by
  induction degree with
  | zero =>
    simp [Certificate.monomial, Basic.eval, -eq_self, -iff_self]; rfl
  | succ degree inductionHypothesis =>
      rw [Certificate.monomial, List.replicate_succ, List.cons_append,
        Basic.eval_cons]
      rw [show List.replicate degree 0 ++ [coefficient] =
          Certificate.monomial degree coefficient by rfl]
      rw [inductionHypothesis, pow_succ]
      simp only [Algebra.Ring.IntCast.cast_zero, zero_add]
      ring1

/-- Coefficients of `X^modulus-X`. -/
@[expose] def frobenius (modulus : Nat) : List Int :=
  Basic.Certificate.add (Certificate.monomial modulus 1)
    (Certificate.monomial 1 (-1))

/-- The Frobenius coefficient table evaluates to `value^modulus - value`. -/
theorem eval_frobenius {K : Type*} [ExplicitField K]
    (modulus : Nat) (value : K) :
    Basic.eval (frobenius modulus) value = value ^ modulus - value := by
  rw [frobenius, Basic.eval_add, eval_monomial,
    eval_monomial]
  simp only [Int.cast_one, one_mul]
  ring1
end Purelib.Polynomial.Ascending.Integer.Products

end

end

section
@[expose] public section

namespace Purelib.Polynomial.Ascending.Integer.Products.ExerciseEightThirteen.IntegerPolynomial

variable {K : Type*} [ExplicitField K]

section ExerciseEightThirteen
section IntegerPolynomial

/-- Evaluation of a `Fin`-indexed coefficient product respects pointwise
equality, even when its two sides are evaluated at different points. -/
theorem
  eval_coefficientProductFin_congr
  : ∀ (count : Nat)
    (left right : Fin count → List Int) (leftPoint rightPoint : K),
    (∀ index, Basic.eval (left index) leftPoint =
      Basic.eval (right index) rightPoint) →
    Basic.eval (Dense.Rational.FiniteProduct.Integer.coefficientProductFin count left)
        leftPoint =
      Basic.eval (Dense.Rational.FiniteProduct.Integer.coefficientProductFin count right)
        rightPoint
  | 0, left, right, leftPoint, rightPoint, pointwise => by
      simp only [Dense.Rational.FiniteProduct.Integer.coefficientProductFin_zero,
        Basic.eval_cons, Basic.eval_nil, Int.cast_one, mul_zero, add_zero, -eq_self,
          -iff_self] ; rfl
  | count + 1, left, right, leftPoint, rightPoint, pointwise => by
      rw [Dense.Rational.FiniteProduct.Integer.coefficientProductFin_succ,
        Dense.Rational.FiniteProduct.Integer.coefficientProductFin_succ,
        Basic.eval_mul, Basic.eval_mul,

          eval_coefficientProductFin_congr
          count
          (fun index => left index.castSucc)
          (fun index => right index.castSucc) leftPoint rightPoint
          (fun index => pointwise index.castSucc),
        pointwise (Fin.last count)]
end IntegerPolynomial
end ExerciseEightThirteen
end Purelib.Polynomial.Ascending.Integer.Products.ExerciseEightThirteen.IntegerPolynomial

end

section
@[expose] public section

namespace Purelib.Polynomial.Ascending.Integer.Products

/-! ## Finite integer polynomials -/

section IntPolynomial

/-- Place the integer coefficient at its requested degree after a finite zero prefix. -/
def TorusInvariants.monomial (degree : Nat) (coefficient : Int) :
  (List Int) :=
  List.replicate degree 0 ++ [coefficient]

/-- Construct the ascending integer table for `1 - X^exponent`. -/
def oneSubPower (exponent : Nat) : (List Int) :=
  Basic.TorusInvariants.add [1] (TorusInvariants.monomial exponent (-1))
end IntPolynomial
end Purelib.Polynomial.Ascending.Integer.Products

end
