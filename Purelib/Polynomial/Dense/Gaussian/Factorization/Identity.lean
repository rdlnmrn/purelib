module
public import Purelib.Polynomial.Dense.Division.Synthetic
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.GCD
public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation
import Purelib.Polynomial.Dense.Leading
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Multiplication

import Purelib.Tactic.Ring
import Purelib.Data.Bool.Decide
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation

/-!
# Finite displayed factorization identities

An exactly zero coefficient difference certifies the retained product of two
dense Gaussian polynomials. Checking the original bounded candidate list
establishes that coefficient identity; scalar evaluation and leading-term
certificates retain its pointwise and degree consequences.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Factorization.Identity

open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic
open _root_.Purelib.Polynomial.Dense.Basic renaming CoefficientPolynomial -> Dense
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Leading
open _root_.Purelib.Polynomial.Dense.Leading renaming CoefficientPolynomial -> Dense
open Purelib.Polynomial.Dense.Gaussian.Basic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Bool

/-- A retained target differs from its two-factor product by zero coefficients.

The executable zero test reads the normalized finite coefficient difference
of the original target and the same ordered product. -/
public abbrev ProductIdentity (p left right : Basic.CanonicalCoefficients.CoefficientPolynomial) : Prop :=
  (p - left * right).isZero = true

/-- The original product candidate evaluations certify its coefficient identity.

Every displayed point comes from the candidate list of the same target-minus-
product difference. Its finite root-count certificate then gives zero coefficients. -/
public theorem factorizationOfCandidateEvals
    (p left right : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (identity : ∀ point ∈
      NonzeroEvaluation.candidates (p - left * right),
      p.eval point = left.eval point * right.eval point) :
    ProductIdentity p left right := by
  apply NonzeroEvaluation.difference_isZero_of_candidate_evals
  intro point member
  rw [DensePolynomial.eval_mul]
  exact identity point member

/-- A nonzero normalized target forces its displayed right factor to be nonzero.

A zero right factor makes the same product zero and reduces the retained
coefficient difference to the target, contradicting its nonzero zero-test value. -/
public theorem right_isZero_false
    {p left right : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (pNonzero : p.isZero = false) (pNormalized : p.normalize = p)
    (factorization : ProductIdentity p left right) :
    right.isZero = false := by
  by_cases rightZero : right.isZero = true
  · have productZero : left * right = (0 : Basic.CanonicalCoefficients.CoefficientPolynomial) :=
      DensePolynomial.mul_eq_zero_of_isZero_right rightZero
    change (p - left * right).isZero = true at factorization
    rw [productZero] at factorization
    have targetZero : p.isZero = true := by
      change (p + -(0 : Basic.CanonicalCoefficients.CoefficientPolynomial)).isZero = true at factorization
      have negZero : -(0 : Basic.CanonicalCoefficients.CoefficientPolynomial) = 0 := rfl
      rw [negZero, DensePolynomial.add_zero_normalize, pNormalized] at factorization
      exact factorization
    rw [pNonzero] at targetZero
    exact Bool.noConfusion targetZero
  · exact Decide.bool_eq_false_of_not_eq_true _ rightZero

/-- The retained nonzero factors have natural degrees summing to the target degree.

The zero coefficient difference identifies the target and product leading
degrees. The original multiplication count certificate supplies their sum. -/
public theorem factor_natDegree_add
    {p left right : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (pNonzero : p.isZero = false) (pNormalized : p.normalize = p)
    (leftNonzero : left.isZero = false) (rightNonzero : right.isZero = false)
    (factorization : ProductIdentity p left right) :
    left.natDegree + right.natDegree = p.natDegree := by
  have productNonzero := DensePolynomial.isZero_mul_eq_false leftNonzero rightNonzero
  have degree := LeadingTerm.natDegree_eq_of_sub_isZero pNonzero
    productNonzero pNormalized (DensePolynomial.normalize_mul left right) factorization
  rw [DensePolynomial.natDegree_mul leftNonzero rightNonzero] at degree
  exact degree.symm

/-- A zero coefficient difference gives the corresponding scalar product identity.

Evaluate the original difference at the supplied point, then cancel that zero
scalar difference directly. The same ordered factors supply the product value. -/
public theorem eval_factorization
    {p left right : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (factorization : ProductIdentity p left right) (point : Canonical) :
    p.eval point = left.eval point * right.eval point := by
  have differenceZero := DensePolynomial.eval_eq_zero_of_isZero factorization point
  rewrite [DensePolynomial.eval_sub] at differenceZero
  calc
    p.eval point =
        (p.eval point - (left * right).eval point) + (left * right).eval point := by ring0
    _ = 0 + (left * right).eval point :=
      congrArg (fun value => value + (left * right).eval point) differenceZero
    _ = (left * right).eval point := zero_add _
    _ = left.eval point * right.eval point := DensePolynomial.eval_mul left right point

/-- Synthetic division at an exact Gaussian root gives a coefficient-level factorization
by its translated coordinate and the original division quotient. -/
public theorem of_root {p : Basic.CanonicalCoefficients.CoefficientPolynomial} {z : Canonical} (root : p.eval z = 0) :
    ProductIdentity p (Linear.Translated.translatedCoordinate z) (Dense.Division.Synthetic.divide p z).quotient := by
  let d := Dense.Division.Synthetic.divide p z
  apply factorizationOfCandidateEvals
  intro t _
  rw [Linear.Translated.translatedCoordinate_eval]
  have h := d.eval_eq t
  rwa [d.remainder_eval, root, add_zero] at h

/-- A nonzero original source forces its retained right factor to be nonzero without a source-normalization premise.

The original pointwise product identity is transported through normalization
once. The normalized nonzero-complement theorem supplies the same conclusion
for the same original factor and cofactor owners.
-/
public theorem right_nonzero
    {p left right : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (pNonzero : p.isZero = false) (factorization : ProductIdentity p left right) :
    right.isZero = false := by
  have normalized : ProductIdentity p.normalize left right :=
    factorizationOfCandidateEvals p.normalize left right
      (fun point _ => (DensePolynomial.eval_normalize p point).trans
        (eval_factorization factorization point))
  exact right_isZero_false ((DensePolynomial.isZero_normalize p).trans pNonzero)
    (DensePolynomial.normalize_normalize p) normalized

/-- A zero coefficient difference identifies the retained derivative evaluations.

The finite derivative difference certificate is specialized at the original
supplied Gaussian point, using the same target and ordered product. -/
public theorem eval_derivative_factorization
    {p left right : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (factorization : ProductIdentity p left right) (point : Canonical) :
    (GCD.derivative p).eval point =
      (GCD.derivative (left * right)).eval point :=
  Derivative.eval_derivative_eq_of_sub_isZero
    factorization point

/-- Swapping the displayed factors preserves their coefficient product identity.

Commuting scalar evaluation certifies each original candidate of the target
minus the swapped product. The finite candidate certificate gives its zero difference. -/
public theorem factorization_swap
    {p left right : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (factorization : ProductIdentity p left right) :
    ProductIdentity p right left := by
  apply factorizationOfCandidateEvals
  intro point _
  rw [eval_factorization factorization point]
  exact Purelib.Data.Gaussian.Basic.mul_comm _ _

/-- A checked product identity identifies the source's normalized coefficients with the same ordered factor product.

Finite Gaussian probe extensionality compares the original normalized source
and normalized product. The retained coefficient identity supplies every scalar
evaluation equality, so no infinite-carrier root argument is used.
-/
public theorem normalized_product
    {p left right : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (factorization : ProductIdentity p left right) : p.normalize = left * right :=
  Extensionality.gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize p) (DensePolynomial.normalize_mul left right)
    (fun point => (DensePolynomial.eval_normalize p point).trans
      ((eval_factorization factorization point).trans (DensePolynomial.eval_mul left right point).symm))

end Purelib.Polynomial.Dense.Gaussian.Factorization.Identity

public section

namespace Purelib.Polynomial.Dense.Gaussian.Factorization.Identity

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Cancel a coprime polynomial factor using the original retained Bezout coefficients and cached quotient.

The actual other-times-target product is a displayed multiple of the
original divisor. Its original unit identity computes the missing quotient
as left-times-target plus right-times-factor. The supplied quotient and its
factory equation retain that exact computation without rebuilding either
Bezout coefficient or an original Euclidean result.
-/
theorem cancel_product (divisor other target factor left right quotient : CoefficientPolynomial)
    (quotientOriginal : quotient = left * target + right * factor)
    (unit : ∀ point : Canonical, 1 = left.eval point * divisor.eval point + right.eval point * other.eval point)
    (factorization : ProductIdentity (other * target) divisor factor) :
    ProductIdentity target divisor quotient := by
  apply factorizationOfCandidateEvals
  intro point _
  have original := (DensePolynomial.eval_mul other target point).symm.trans
    (eval_factorization factorization point)
  have cached := (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) quotientOriginal).trans
    ((DensePolynomial.eval_add _ _ _).trans (congrArg₂ (fun first last : Canonical => first + last)
      (DensePolynomial.eval_mul _ _ _) (DensePolynomial.eval_mul _ _ _)))
  have scalar (divisor other target factor left right : Canonical)
      (unit : (1 : Canonical) = left * divisor + right * other)
      (product : other * target = divisor * factor) :
      target = divisor * (left * target + right * factor) := by
    calc
      _ = target * 1 := by ring1
      _ = target * (left * divisor + right * other) := congrArg (fun value : Canonical => target * value) unit
      _ = divisor * (left * target) + right * (other * target) := by ring1
      _ = divisor * (left * target) + right * (divisor * factor) :=
        congrArg (fun value : Canonical => divisor * (left * target) + right * value) product
      _ = _ := by ring1
  exact (scalar _ _ _ _ _ _ (unit point) original).trans
    (congrArg (fun value : Canonical => divisor.eval point * value) cached.symm)

end Purelib.Polynomial.Dense.Gaussian.Factorization.Identity

end
