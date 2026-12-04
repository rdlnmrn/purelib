module

public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Leading
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Nat.Order
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite degree obstructions for quotient differential equations

The original numerator, denominator and supplied derivative tables determine
an actual cleared quotient derivative and its constant or polynomial-multiple
residual. Finite coefficient counts expose the residual's nonzero leading term.
-/

public section

namespace Purelib.Polynomial.Dense.Derivative.Quotient

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Nat
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Leading (LeadingTerm DegreeBelow)

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-- Clear the quotient derivative using the supplied original coefficient and derivative tables. -/
@[expose] def numerator (p q dp dq : DensePolynomial K) : DensePolynomial K := dp * q - p * dq

/-- Subtract a constant multiple of the original numerator-denominator product from its cleared derivative. -/
@[expose] def residual (coefficient : K) (p q dp dq : DensePolynomial K) : DensePolynomial K :=
  let derivativeNumerator := numerator p q dp dq
  let product := p * q
  derivativeNumerator - DensePolynomial.scale coefficient product

/-- The actual quotient derivative has strictly fewer coefficient slots than its original nonzero product.

Both supplied derivative tables retain their original defining equations.
The finite derivative-count bounds cover constant inputs and zero derivatives.
-/
theorem numerator_degreeCount_lt (p q dp dq : DensePolynomial K)
    (pNonzero : p.isZero = false) (qNonzero : q.isZero = false)
    (dp_eq : dp = derivative p) (dq_eq : dq = derivative q) :
    (numerator p q dp dq).degreeCount < (p * q).degreeCount := by
  cases dp_eq
  cases dq_eq
  have dpBound := derivative_degreeCount_add_one_le pNonzero
  have dqBound := derivative_degreeCount_add_one_le qNonzero
  have pCount := DensePolynomial.natDegree_add_one_eq_degreeCount pNonzero
  have qCount := DensePolynomial.natDegree_add_one_eq_degreeCount qNonzero
  have productNonzero := DensePolynomial.isZero_mul_eq_false pNonzero qNonzero
  have productCount := DensePolynomial.natDegree_add_one_eq_degreeCount productNonzero
  have productDegree := DensePolynomial.natDegree_mul pNonzero qNonzero
  have leftBound := DensePolynomial.degreeCount_mul_le (derivative p) q
  have rightBound := DensePolynomial.degreeCount_mul_le p (derivative q)
  have leftPred : (derivative p * q).degreeCount ≤ (p * q).degreeCount - 1 := by omega0
  have rightPred : (p * derivative q).degreeCount ≤ (p * q).degreeCount - 1 := by omega0
  have predecessorLt : (p * q).degreeCount - 1 < (p * q).degreeCount := by omega0
  have differenceBound := DensePolynomial.degreeCount_sub_le_of_normalized
    (q := p * derivative q) (DensePolynomial.normalize_mul (derivative p) q)
  change (derivative p * q - p * derivative q).degreeCount < (p * q).degreeCount
  exact Nat.lt_of_le_of_lt (Nat.le_trans differenceBound (Order.max_le leftPred rightPred)) predecessorLt

/-- The residual retains the negated nonzero scaled-product leading term.

The derivative numerator is strictly below the original product degree.
Subtracting that product therefore leaves its actual nonzero leading term.
-/
theorem residual_leading (coefficient : K) (p q dp dq : DensePolynomial K)
    (coefficientNonzero : coefficient ≠ 0) (pNonzero : p.isZero = false) (qNonzero : q.isZero = false)
    (dp_eq : dp = derivative p) (dq_eq : dq = derivative q) :
    LeadingTerm (residual coefficient p q dp dq) (p * q).natDegree
      (-(coefficient * (p * q).leadingCoeff)) := by
  have productNonzero := DensePolynomial.isZero_mul_eq_false pNonzero qNonzero
  have productLeading := LeadingTerm.ofNormalized productNonzero (DensePolynomial.normalize_mul p q)
  have scaled := productLeading.scale coefficientNonzero
  have count := numerator_degreeCount_lt p q dp dq pNonzero qNonzero dp_eq dq_eq
  have productCount := DensePolynomial.natDegree_add_one_eq_degreeCount productNonzero
  have below : DegreeBelow (numerator p q dp dq) (p * q).natDegree :=
    ⟨DensePolynomial.normalize_sub _ _, by omega0⟩
  exact scaled.belowSub below

/-- A nonzero constant multiple equation has a proved nonzero residual for every nonzero rational quotient. -/
theorem residual_nonzero (coefficient : K) (p q dp dq : DensePolynomial K)
    (coefficientNonzero : coefficient ≠ 0) (pNonzero : p.isZero = false) (qNonzero : q.isZero = false)
    (dp_eq : dp = derivative p) (dq_eq : dq = derivative q) :
    (residual coefficient p q dp dq).isZero = false :=
  (residual_leading coefficient p q dp dq coefficientNonzero pNonzero qNonzero dp_eq dq_eq).nonzero

/-- Clear a polynomial-multiple differential equation using the supplied original quotient and derivative tables. -/
@[expose] def polynomialResidual (coefficient p q dp dq : DensePolynomial K) : DensePolynomial K :=
  numerator p q dp dq - coefficient * (p * q)

/-- The original quotient derivative lies strictly below every nonzero polynomial multiple of its numerator product. -/
theorem numerator_degreeCount_le_polynomial_degree (coefficient p q dp dq : DensePolynomial K)
    (coefficientNonzero : coefficient.isZero = false)
    (pNonzero : p.isZero = false) (qNonzero : q.isZero = false)
    (dp_eq : dp = derivative p) (dq_eq : dq = derivative q) :
    (numerator p q dp dq).degreeCount ≤ (coefficient * (p * q)).natDegree := by
  have smaller := numerator_degreeCount_lt p q dp dq pNonzero qNonzero dp_eq dq_eq
  have productNonzero := DensePolynomial.isZero_mul_eq_false pNonzero qNonzero
  have productCount := DensePolynomial.natDegree_add_one_eq_degreeCount productNonzero
  have degree := DensePolynomial.natDegree_mul coefficientNonzero productNonzero
  omega0

/-- The polynomial-multiple residual retains the genuine nonzero negated product leading coefficient. -/
theorem polynomialResidual_leading (coefficient p q dp dq : DensePolynomial K)
    (coefficientNonzero : coefficient.isZero = false)
    (pNonzero : p.isZero = false) (qNonzero : q.isZero = false)
    (dp_eq : dp = derivative p) (dq_eq : dq = derivative q) :
    LeadingTerm (polynomialResidual coefficient p q dp dq) (coefficient * (p * q)).natDegree
      (-(coefficient * (p * q)).leadingCoeff) := by
  have productNonzero := DensePolynomial.isZero_mul_eq_false coefficientNonzero
    (DensePolynomial.isZero_mul_eq_false pNonzero qNonzero)
  have leading := LeadingTerm.ofNormalized productNonzero (DensePolynomial.normalize_mul coefficient (p * q))
  have below : DegreeBelow (numerator p q dp dq) (coefficient * (p * q)).natDegree :=
    ⟨DensePolynomial.normalize_sub _ _, numerator_degreeCount_le_polynomial_degree coefficient p q dp dq
      coefficientNonzero pNonzero qNonzero dp_eq dq_eq⟩
  exact leading.belowSub below

/-- Every nonzero polynomial coefficient gives a nonzero cleared residual for the same nonzero rational quotient. -/
theorem polynomialResidual_nonzero (coefficient p q dp dq : DensePolynomial K)
    (coefficientNonzero : coefficient.isZero = false)
    (pNonzero : p.isZero = false) (qNonzero : q.isZero = false)
    (dp_eq : dp = derivative p) (dq_eq : dq = derivative q) :
    (polynomialResidual coefficient p q dp dq).isZero = false :=
  (polynomialResidual_leading coefficient p q dp dq coefficientNonzero pNonzero qNonzero dp_eq dq_eq).nonzero

end Purelib.Polynomial.Dense.Derivative.Quotient
