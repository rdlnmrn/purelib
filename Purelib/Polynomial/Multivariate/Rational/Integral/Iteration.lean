module

public import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Monomial
import Purelib.Polynomial.Ascending.Rational.Evaluation
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Original rectangle moments as iterated coefficient integrals

The actual first-coordinate interval moments are applied to the original
ordered sparse coefficients. The retained second-coordinate table remains
an original ascending rational polynomial. Its values are actual original
horizontal integrals, and its integral is the same original rectangle moment.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

namespace Term

/-- Integrate the original first-coordinate power and retain the same second-coordinate monomial. -/
@[expose] def integrateHorizontal (start finish : Rational) (term : Term Rational 2) : CoefficientPolynomial :=
  Monomial.monomial (term.monomial.exponent 1)
    (term.coefficient * Integral.moment (term.monomial.exponent 0) start finish)

/-- The retained term table evaluates to its same original first-coordinate interval moment. -/
theorem integrateHorizontal_eval (start finish ordinate : Rational) (term : Term Rational 2) :
    GaussianEvaluation.eval (integrateHorizontal start finish term) ⟨ordinate, 0⟩ =
      (⟨term.weighted (Monomial.horizontalMoment start finish ordinate), 0⟩ : Gaussian.Basic.Canonical) := by
  dsimp only [integrateHorizontal]
  change GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar ordinate) = _
  rewrite [GaussianEvaluation.eval_scalar ordinate, Evaluation.scalarEval_monomial]
  apply Gaussian.Basic.ext
  · change (term.coefficient * Integral.moment (term.monomial.exponent 0) start finish) *
      ordinate ^ term.monomial.exponent 1 = term.coefficient *
        (Integral.moment (term.monomial.exponent 0) start finish * ordinate ^ term.monomial.exponent 1)
    ring1
  · rfl

/-- Integrating the retained second-coordinate term table gives the same product of original interval moments. -/
theorem integrateHorizontal_integral (box : Box) (term : Term Rational 2) :
    Integral.definiteIntegral (integrateHorizontal box.xLower box.xUpper term)
      ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩ =
      (⟨term.weighted (Monomial.rectangleMoment box), 0⟩ : Gaussian.Basic.Canonical) := by
  dsimp only [integrateHorizontal]
  rewrite [Integral.definiteIntegral_monomial]
  apply Gaussian.Basic.ext
  · change (term.coefficient * Integral.moment (term.monomial.exponent 0) box.xLower box.xUpper) *
      Integral.moment (term.monomial.exponent 1) box.yLower box.yUpper = term.coefficient *
        (Integral.moment (term.monomial.exponent 0) box.xLower box.xUpper *
          Integral.moment (term.monomial.exponent 1) box.yLower box.yUpper)
    ring1
  · rfl

end Term

namespace Terms

/-- Apply actual first-coordinate interval moments to the same original ordered coefficient occurrences. -/
@[expose] def integrateHorizontal (start finish : Rational) : List (Term Rational 2) → CoefficientPolynomial
  | [] => Basic.zero
  | first :: remaining =>
      Basic.add (first.integrateHorizontal start finish) (integrateHorizontal start finish remaining)

/-- The actual retained coefficient-list integral table reads its original horizontal moment at every ordinate. -/
theorem integrateHorizontal_eval (start finish ordinate : Rational) (terms : List (Term Rational 2)) :
    GaussianEvaluation.eval (integrateHorizontal start finish terms) ⟨ordinate, 0⟩ =
      (⟨weightedSum (Monomial.horizontalMoment start finish ordinate) terms, 0⟩ : Gaussian.Basic.Canonical) := by
  induction terms with
  | nil => rfl
  | cons first remaining ih =>
      dsimp only [integrateHorizontal]
      rewrite [GaussianEvaluation.eval_add, Term.integrateHorizontal_eval, ih]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        ring1

/-- The original second-coordinate integral of that retained table is the original rectangle moment sum. -/
theorem integrateHorizontal_integral (box : Box) (terms : List (Term Rational 2)) :
    Integral.definiteIntegral (integrateHorizontal box.xLower box.xUpper terms)
      ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩ =
      (⟨weightedSum (Monomial.rectangleMoment box) terms, 0⟩ : Gaussian.Basic.Canonical) := by
  induction terms with
  | nil =>
      exact Integral.definiteIntegral_zero _ _
  | cons first remaining ih =>
      dsimp only [integrateHorizontal]
      rewrite [Integral.definiteIntegral_add, Term.integrateHorizontal_integral, ih]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        ring1

end Terms

namespace Sparse

/-- Construct the original second-coordinate table by integrating the same retained first-coordinate coefficients. -/
@[expose] def integrateHorizontal (start finish : Rational) (polynomial : Sparse Rational 2) : CoefficientPolynomial :=
  Terms.integrateHorizontal start finish polynomial.terms

/-- The actual retained second-coordinate table reads the same original polynomial's horizontal interval moment. -/
theorem integrateHorizontal_eval (start finish ordinate : Rational) (polynomial : Sparse Rational 2) :
    GaussianEvaluation.eval (integrateHorizontal start finish polynomial) ⟨ordinate, 0⟩ =
      (⟨horizontalIntegral start finish ordinate polynomial, 0⟩ : Gaussian.Basic.Canonical) :=
  Terms.integrateHorizontal_eval start finish ordinate polynomial.terms

/-- The retained table reads the actual original first-coordinate coefficient integral at every original ordinate. -/
theorem integrateHorizontal_eval_integral (start finish ordinate : Rational) (polynomial : Sparse Rational 2) :
    GaussianEvaluation.eval (integrateHorizontal start finish polynomial) ⟨ordinate, 0⟩ =
      Integral.definiteIntegral (horizontal ordinate polynomial) ⟨start, 0⟩ ⟨finish, 0⟩ :=
  (integrateHorizontal_eval start finish ordinate polynomial).trans (horizontal_integral _ _ _ polynomial).symm

/-- The exact original rectangle moment is its actual iterated first- then second-coordinate coefficient integral. -/
theorem integrateHorizontal_integral (box : Box) (polynomial : Sparse Rational 2) :
    Integral.definiteIntegral (integrateHorizontal box.xLower box.xUpper polynomial)
      ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩ =
      (⟨rectangleIntegral box polynomial, 0⟩ : Gaussian.Basic.Canonical) :=
  Terms.integrateHorizontal_integral box polynomial.terms

end Sparse

end Purelib.Polynomial.Multivariate
