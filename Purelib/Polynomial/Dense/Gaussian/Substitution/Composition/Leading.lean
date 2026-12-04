module

public import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
public import Purelib.Polynomial.Dense.Composition.Leading
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian.Degree
public import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Data.Gaussian.Field

/-!
# Positive-degree Gaussian composition of a rational table

The original Gaussian outer table is composed with the exact normalized
Gaussian embedding of the ascending rational inner table. Their positive
degrees determine the leading term and positive degree of that same fold.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Substitution.Composition

open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational

/-- The original composition of positive-degree tables has their product degree.

The inner table must already be normalized. The resulting leading-term
certificate concerns the literal original Gaussian composition fold and
retains the original outer and inner leading coefficients.
-/
theorem leading_of_positive (outer inner : CoefficientPolynomial)
    (outerPositive : 0 < outer.natDegree) (innerPositive : 0 < inner.natDegree)
    (innerNormalized : inner.normalize = inner) :
    Dense.Leading.LeadingTerm (compose outer inner) (outer.natDegree * inner.natDegree)
      (outer.leadingCoeff * inner.leadingCoeff ^ outer.natDegree) := by
  have outerNonzero := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos outerPositive
  have innerNonzero := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos innerPositive
  let innerLeading := Dense.Leading.LeadingTerm.ofNormalized innerNonzero innerNormalized
  exact Dense.Composition.Leading.composition_shape outer inner outerNonzero innerLeading innerPositive

/-- The original composition of two positive-degree tables has positive natural degree. -/
theorem degree_positive_of_positive (outer inner : CoefficientPolynomial)
    (outerPositive : 0 < outer.natDegree) (innerPositive : 0 < inner.natDegree)
    (innerNormalized : inner.normalize = inner) : 0 < (compose outer inner).natDegree := by
  have shape := leading_of_positive outer inner outerPositive innerPositive innerNormalized
  rewrite [shape.degree_eq]
  exact Nat.mul_pos outerPositive innerPositive

/-- The Gaussian embedding of an ascending rational table retains its exact normalized degree. -/
theorem ascending_normalized_degree (inner : Ascending.Rational.Basic.CoefficientPolynomial) :
    (Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending inner)).normalize =
        Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending inner) ∧
      (Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending inner)).natDegree =
        (Rational.Ascending.ofAscending inner).natDegree :=
  ⟨Map.Gaussian.gaussianPolynomial_normalized _ (Rational.Ascending.ofAscending_normalized inner),
    Map.Gaussian.gaussianPolynomial_natDegree _⟩

/-- The actual Gaussian composition with a positive-degree ascending rational table has product degree.

The inner polynomial is the original reversal, normalization and Gaussian
coefficient embedding of the supplied table. Both source degrees and the
complete original composition table are preserved by the certificate.
-/
theorem ascending_leading (outer : CoefficientPolynomial)
    (inner : Ascending.Rational.Basic.CoefficientPolynomial)
    (outerPositive : 0 < outer.natDegree) (innerPositive : 0 < (Rational.Ascending.ofAscending inner).natDegree) :
    Dense.Leading.LeadingTerm
      (compose outer (Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending inner)))
      (outer.natDegree * (Rational.Ascending.ofAscending inner).natDegree)
      (outer.leadingCoeff *
        (Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending inner)).leadingCoeff ^
          outer.natDegree) := by
  let mapped := Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending inner)
  have mappedFacts := ascending_normalized_degree inner
  have mappedPositive : 0 < mapped.natDegree := by
    rewrite [mappedFacts.2]
    exact innerPositive
  have shape := leading_of_positive outer mapped outerPositive mappedPositive mappedFacts.1
  rewrite [mappedFacts.2] at shape
  exact shape

/-- The actual Gaussian composition with a positive-degree ascending rational table has positive degree. -/
theorem ascending_degree_positive (outer : CoefficientPolynomial)
    (inner : Ascending.Rational.Basic.CoefficientPolynomial)
    (outerPositive : 0 < outer.natDegree) (innerPositive : 0 < (Rational.Ascending.ofAscending inner).natDegree) :
    0 < (compose outer
      (Map.Gaussian.gaussianPolynomial (Rational.Ascending.ofAscending inner))).natDegree := by
  have shape := ascending_leading outer inner outerPositive innerPositive
  rewrite [shape.degree_eq]
  exact Nat.mul_pos outerPositive innerPositive

end Purelib.Polynomial.Dense.Gaussian.Substitution.Composition

end
