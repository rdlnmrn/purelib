module
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Affine
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation.Affine
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Substitution.Affine

open Purelib.Polynomial.Dense.Rational

/-!
# Exact affine reparameterization of the finite Cauchy index

Affine substitution maps the actual signed Euclidean chain coefficient by
coefficient.  The endpoint evaluation lists therefore agree exactly.  The
result includes negative slopes, reversed intervals, zero coordinate
polynomials, common polynomial factors, and endpoint zeros.
-/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine

open Purelib.Data.Rat
open Purelib.Polynomial

public section

open Purelib.Polynomial.Dense.Rational.Substitution.Affine (subst subst_isZero subst_degreeCount subst_remainder
  subst_neg subst_eval subst_normalized)

/-- Exact Cauchy-index invariance under an invertible affine parameter change.

The nonzero slope preserves the retained signed Euclidean chain and transports
its two endpoint variations. Coordinate polynomials may vanish or share factors. -/
theorem cauchyIndex2_affine (first second : Dense.Rational.Basic.CoordinatePolynomial) (origin slope left right :
  Fraction.Rational)
    (nonzero : slope ≠ 0) :
    CauchyIndex.Basic.Sturm.cauchyIndex2 (subst first origin slope) (subst second origin slope) left
      right =
      CauchyIndex.Basic.Sturm.cauchyIndex2 first second (origin + slope * left) (origin + slope * right)
        := by
  unfold CauchyIndex.Basic.Sturm.cauchyIndex2
  rw [Dense.Rational.SignedRemainder.Affine.signedRemainderChain_affine second first origin slope nonzero]
  rw [Dense.Rational.SignedRemainder.Variation.Affine.endpointVariation2_affine,
    Dense.Rational.SignedRemainder.Variation.Affine.endpointVariation2_affine]

/-- Pointwise affine readbacks preserve the exact index of the original finite coordinate polynomials.

The transformed polynomials need not be normalized. Finite coefficient
extensionality identifies their normalizations with the retained affine
substitutions, including negative slopes and endpoint zeros.
-/
theorem cauchyIndex2_affine_of_evaluations
    (first second transformedFirst transformedSecond : Dense.Rational.Basic.CoordinatePolynomial)
    (origin slope left right : Fraction.Rational) (nonzero : slope ≠ 0)
    (firstReadback : ∀ point, transformedFirst.eval point = first.eval (origin + slope * point))
    (secondReadback : ∀ point, transformedSecond.eval point = second.eval (origin + slope * point)) :
    CauchyIndex.Basic.Sturm.cauchyIndex2 transformedFirst transformedSecond left right =
      CauchyIndex.Basic.Sturm.cauchyIndex2 first second
        (origin + slope * left) (origin + slope * right) := by
  have firstEq : transformedFirst.normalize = subst first origin slope := by
    apply Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
      (Dense.Basic.DensePolynomial.normalize_normalize _) (subst_normalized _ _ _)
    intro point
    rewrite [Dense.Basic.DensePolynomial.eval_normalize, subst_eval]
    exact firstReadback point
  have secondEq : transformedSecond.normalize = subst second origin slope := by
    apply Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
      (Dense.Basic.DensePolynomial.normalize_normalize _) (subst_normalized _ _ _)
    intro point
    rewrite [Dense.Basic.DensePolynomial.eval_normalize, subst_eval]
    exact secondReadback point
  rewrite [← CauchyIndex.Basic.cauchyIndex2_normalize, firstEq, secondEq]
  exact cauchyIndex2_affine first second origin slope left right nonzero

end

end Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
