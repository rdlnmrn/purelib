module

public import Purelib.Polynomial.Multivariate.Rational.Partial
public import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
public import Purelib.Polynomial.Ascending.Rational.Integral
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-!
# Exact original plane polynomial moments and side integrals

Monomial moments multiply the two original coefficient-FTC interval moments.
Finite weighted sums preserve original sparse normalization and cancellation.
The actual coordinate partials recover opposite side integrals, giving the
polynomial Green identity on the same original rational box.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

namespace Monomial

/-- The exact rectangle moment of the same original two-coordinate exponent vector. -/
@[expose] def rectangleMoment (box : Box) (monomial : Monomial 2) : Rational :=
  Integral.moment (monomial.exponent 0) box.xLower box.xUpper *
    Integral.moment (monomial.exponent 1) box.yLower box.yUpper

/-- The original horizontal interval moment at a fixed original second coordinate. -/
@[expose] def horizontalMoment (start finish ordinate : Rational) (monomial : Monomial 2) : Rational :=
  Integral.moment (monomial.exponent 0) start finish * ordinate ^ monomial.exponent 1

/-- The original vertical interval moment at a fixed original first coordinate. -/
@[expose] def verticalMoment (start finish abscissa : Rational) (monomial : Monomial 2) : Rational :=
  abscissa ^ monomial.exponent 0 * Integral.moment (monomial.exponent 1) start finish

end Monomial

namespace Term

/-- The moment of the actual first-coordinate derivative is the original right-minus-left side reading. -/
theorem rectangle_partial_x (box : Box) (term : Term Rational 2) :
    (term.derivative 0).weighted (Monomial.rectangleMoment box) =
      term.weighted (fun monomial =>
        monomial.verticalMoment box.yLower box.yUpper box.xUpper -
          monomial.verticalMoment box.yLower box.yUpper box.xLower) := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              change (coefficient * (first : Rational)) *
                  (Integral.moment (first - 1) box.xLower box.xUpper *
                    Integral.moment second box.yLower box.yUpper) =
                coefficient * (box.xUpper ^ first * Integral.moment second box.yLower box.yUpper -
                  box.xLower ^ first * Integral.moment second box.yLower box.yUpper)
              calc
                _ = coefficient * ((first : Rational) * Integral.moment (first - 1) box.xLower box.xUpper) *
                    Integral.moment second box.yLower box.yUpper := by ring1
                _ = _ := by rewrite [Integral.moment_derivative]; ring1

/-- The rectangle moment of the actual second-coordinate derivative is the same original top-minus-bottom reading. -/
theorem rectangle_partial_y (box : Box) (term : Term Rational 2) :
    (term.derivative 1).weighted (Monomial.rectangleMoment box) =
      term.weighted (fun monomial =>
        monomial.horizontalMoment box.xLower box.xUpper box.yUpper -
          monomial.horizontalMoment box.xLower box.xUpper box.yLower) := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              change (coefficient * (second : Rational)) *
                  (Integral.moment first box.xLower box.xUpper *
                    Integral.moment (second - 1) box.yLower box.yUpper) =
                coefficient * (Integral.moment first box.xLower box.xUpper * box.yUpper ^ second -
                  Integral.moment first box.xLower box.xUpper * box.yLower ^ second)
              calc
                _ = coefficient * Integral.moment first box.xLower box.xUpper *
                    ((second : Rational) * Integral.moment (second - 1) box.yLower box.yUpper) := by ring1
                _ = _ := by rewrite [Integral.moment_derivative]; ring1

end Term

namespace Sparse

/-- Sum exact rectangle moments of the original canonical polynomial coefficient occurrences. -/
@[expose] def rectangleIntegral (box : Box) (polynomial : Sparse Rational 2) : Rational :=
  weightedSum (Monomial.rectangleMoment box) polynomial

/-- The original constant polynomial has its scalar times the same exact coordinate-area moment. -/
theorem rectangleIntegral_constant (box : Box) (value : Rational) :
    rectangleIntegral box (constant value) = value * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) := by
  rewrite [rectangleIntegral, weightedSum_constant]
  change value * (Integral.moment 0 box.xLower box.xUpper * Integral.moment 0 box.yLower box.yUpper) = _
  have zeroMoment (first last : Rational) : Integral.moment 0 first last = last - first := by
    change (last ^ 1 - first ^ 1) / 1 = last - first
    rewrite [pow_one, pow_one, Rat.Fraction.Field.div_eq_mul_inv_direct,
      show (1 : Rational)⁻¹ = 1 by decide]
    ring1
  rewrite [zeroMoment, zeroMoment]
  rfl

/-- Subtracting original sparse polynomial tables subtracts their same exact rectangle moments. -/
theorem rectangleIntegral_sub (box : Box) (left right : Sparse Rational 2) :
    rectangleIntegral box (sub left right) = rectangleIntegral box left - rectangleIntegral box right :=
  weightedSum_sub (Monomial.rectangleMoment box) left right

/-- Sum exact horizontal interval moments of the original polynomial at its fixed second coordinate. -/
@[expose] def horizontalIntegral (start finish ordinate : Rational) (polynomial : Sparse Rational 2) : Rational :=
  weightedSum (Monomial.horizontalMoment start finish ordinate) polynomial

/-- Sum exact vertical interval moments of the original polynomial at its fixed first coordinate. -/
@[expose] def verticalIntegral (start finish abscissa : Rational) (polynomial : Sparse Rational 2) : Rational :=
  weightedSum (Monomial.verticalMoment start finish abscissa) polynomial

/-- The actual original first-coordinate derivative integrates to the same original right-minus-left side reading. -/
theorem rectangle_partial_x (box : Box) (polynomial : Sparse Rational 2) :
    rectangleIntegral box (derivative 0 polynomial) =
      verticalIntegral box.yLower box.yUpper box.xUpper polynomial -
        verticalIntegral box.yLower box.yUpper box.xLower polynomial := by
  change weightedSum (Monomial.rectangleMoment box) (derivative 0 polynomial) = _
  rewrite [derivative, weightedSum_ofTerms]
  exact (Terms.weightedSum_map (Monomial.rectangleMoment box)
    (fun monomial => monomial.verticalMoment box.yLower box.yUpper box.xUpper -
      monomial.verticalMoment box.yLower box.yUpper box.xLower)
    (Term.derivative 0) (Term.rectangle_partial_x box) polynomial.terms).trans
      (Terms.weightedSum_difference _ _ polynomial.terms)

/-- The actual original second-coordinate derivative integrates to the same original top-minus-bottom reading. -/
theorem rectangle_partial_y (box : Box) (polynomial : Sparse Rational 2) :
    rectangleIntegral box (derivative 1 polynomial) =
      horizontalIntegral box.xLower box.xUpper box.yUpper polynomial -
        horizontalIntegral box.xLower box.xUpper box.yLower polynomial := by
  change weightedSum (Monomial.rectangleMoment box) (derivative 1 polynomial) = _
  rewrite [derivative, weightedSum_ofTerms]
  exact (Terms.weightedSum_map (Monomial.rectangleMoment box)
    (fun monomial => monomial.horizontalMoment box.xLower box.xUpper box.yUpper -
      monomial.horizontalMoment box.xLower box.xUpper box.yLower)
    (Term.derivative 1) (Term.rectangle_partial_y box) polynomial.terms).trans
      (Terms.weightedSum_difference _ _ polynomial.terms)

/-- Exact polynomial Green compares the original curl moment with the same four oriented side readings.

The original partial derivatives and sparse subtraction construct the curl.
The finite coefficient FTC evaluates each derivative moment; cancellation and
normalization preserve the same original weighted coefficient sums.
-/
theorem rectangle_green (box : Box) (horizontal vertical : Sparse Rational 2) :
    rectangleIntegral box (sub (derivative 0 vertical) (derivative 1 horizontal)) =
      horizontalIntegral box.xLower box.xUpper box.yLower horizontal +
        verticalIntegral box.yLower box.yUpper box.xUpper vertical -
          horizontalIntegral box.xLower box.xUpper box.yUpper horizontal -
            verticalIntegral box.yLower box.yUpper box.xLower vertical := by
  change weightedSum (Monomial.rectangleMoment box) (sub _ _) = _
  rewrite [weightedSum_sub]
  change rectangleIntegral box (derivative 0 vertical) - rectangleIntegral box (derivative 1 horizontal) = _
  rewrite [rectangle_partial_x, rectangle_partial_y]
  ring1

end Sparse

namespace Term

/-- Restrict this original term to its actual horizontal coordinate line. -/
@[expose] def horizontal (ordinate : Rational) (term : Term Rational 2) : CoefficientPolynomial :=
  Monomial.monomial (term.monomial.exponent 0) (term.coefficient * ordinate ^ term.monomial.exponent 1)

/-- Restrict this original term to its actual vertical coordinate line. -/
@[expose] def vertical (abscissa : Rational) (term : Term Rational 2) : CoefficientPolynomial :=
  Monomial.monomial (term.monomial.exponent 1) (term.coefficient * abscissa ^ term.monomial.exponent 0)

/-- The actual horizontal restriction reads the same original term at the same original coordinate point. -/
theorem horizontal_eval (ordinate abscissa : Rational) (term : Term Rational 2) :
    GaussianEvaluation.eval (term.horizontal ordinate) ⟨abscissa, 0⟩ =
      ⟨term.eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              change GaussianEvaluation.eval (Monomial.monomial first (coefficient * ordinate ^ second))
                (Gaussian.RationalEmbedding.ComplexLog.scalar abscissa) = _
              rewrite [GaussianEvaluation.eval_scalar abscissa, Evaluation.scalarEval_monomial]
              apply Gaussian.Basic.ext
              · change (coefficient * ordinate ^ second) * abscissa ^ first =
                  coefficient * (abscissa ^ first * (ordinate ^ second * 1))
                ring1
              · rfl

/-- The actual vertical restriction reads the same original term at the same original coordinate point. -/
theorem vertical_eval (abscissa ordinate : Rational) (term : Term Rational 2) :
    GaussianEvaluation.eval (term.vertical abscissa) ⟨ordinate, 0⟩ =
      ⟨term.eval (fun index => if index.val = 0 then abscissa else ordinate), 0⟩ := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              change GaussianEvaluation.eval (Monomial.monomial second (coefficient * abscissa ^ first))
                (Gaussian.RationalEmbedding.ComplexLog.scalar ordinate) = _
              rewrite [GaussianEvaluation.eval_scalar ordinate, Evaluation.scalarEval_monomial]
              apply Gaussian.Basic.ext
              · change (coefficient * abscissa ^ first) * ordinate ^ second =
                  coefficient * (abscissa ^ first * (ordinate ^ second * 1))
                ring1
              · rfl

/-- The actual horizontal restriction integral is the same original term's exact horizontal moment. -/
theorem horizontal_integral (start finish ordinate : Rational) (term : Term Rational 2) :
    Integral.definiteIntegral (term.horizontal ordinate) ⟨start, 0⟩ ⟨finish, 0⟩ =
      ⟨term.weighted (Monomial.horizontalMoment start finish ordinate), 0⟩ := by
  change Integral.definiteIntegral (Monomial.monomial _ _) _ _ = _
  rewrite [Integral.definiteIntegral_monomial]
  apply Gaussian.Basic.ext
  · change (term.coefficient * ordinate ^ term.monomial.exponent 1) *
      Integral.moment (term.monomial.exponent 0) start finish =
        term.coefficient * (Integral.moment (term.monomial.exponent 0) start finish *
          ordinate ^ term.monomial.exponent 1)
    ring1
  · rfl

/-- The actual vertical restriction integral is the same original term's exact vertical moment. -/
theorem vertical_integral (start finish abscissa : Rational) (term : Term Rational 2) :
    Integral.definiteIntegral (term.vertical abscissa) ⟨start, 0⟩ ⟨finish, 0⟩ =
      ⟨term.weighted (Monomial.verticalMoment start finish abscissa), 0⟩ := by
  change Integral.definiteIntegral (Monomial.monomial _ _) _ _ = _
  rewrite [Integral.definiteIntegral_monomial]
  apply Gaussian.Basic.ext
  · change (term.coefficient * abscissa ^ term.monomial.exponent 0) *
      Integral.moment (term.monomial.exponent 1) start finish =
        term.coefficient * (abscissa ^ term.monomial.exponent 0 *
          Integral.moment (term.monomial.exponent 1) start finish)
    ring1
  · rfl

end Term

namespace Terms

/-- Accumulate actual horizontal restrictions from the same original ordered coefficient occurrences. -/
@[expose] def horizontal (ordinate : Rational) : List (Term Rational 2) → CoefficientPolynomial
  | [] => Basic.zero
  | first :: remaining => Basic.add (first.horizontal ordinate) (horizontal ordinate remaining)

/-- Accumulate actual vertical restrictions from the same original ordered coefficient occurrences. -/
@[expose] def vertical (abscissa : Rational) : List (Term Rational 2) → CoefficientPolynomial
  | [] => Basic.zero
  | first :: remaining => Basic.add (first.vertical abscissa) (vertical abscissa remaining)

/-- The accumulated actual horizontal restriction reads the same original finite polynomial term list. -/
theorem horizontal_eval (ordinate abscissa : Rational) : ∀ terms,
    GaussianEvaluation.eval (horizontal ordinate terms) ⟨abscissa, 0⟩ =
      ⟨eval (fun index => if index.val = 0 then abscissa else ordinate) terms, 0⟩
  | [] => rfl
  | first :: remaining => by
      change GaussianEvaluation.eval (Basic.add _ _) _ = _
      rewrite [GaussianEvaluation.eval_add, Term.horizontal_eval, horizontal_eval ordinate abscissa remaining]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        exact Rat.Fraction.Field.zero_add 0

/-- The accumulated actual vertical restriction reads the same original finite polynomial term list. -/
theorem vertical_eval (abscissa ordinate : Rational) : ∀ terms,
    GaussianEvaluation.eval (vertical abscissa terms) ⟨ordinate, 0⟩ =
      ⟨eval (fun index => if index.val = 0 then abscissa else ordinate) terms, 0⟩
  | [] => rfl
  | first :: remaining => by
      change GaussianEvaluation.eval (Basic.add _ _) _ = _
      rewrite [GaussianEvaluation.eval_add, Term.vertical_eval, vertical_eval abscissa ordinate remaining]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        exact Rat.Fraction.Field.zero_add 0

/-- The accumulated actual horizontal restriction integral is the same finite weighted coefficient moment. -/
theorem horizontal_integral (start finish ordinate : Rational) : ∀ terms,
    Integral.definiteIntegral (horizontal ordinate terms) ⟨start, 0⟩ ⟨finish, 0⟩ =
      ⟨weightedSum (Monomial.horizontalMoment start finish ordinate) terms, 0⟩
  | [] => Integral.definiteIntegral_zero _ _
  | first :: remaining => by
      change Integral.definiteIntegral (Basic.add _ _) _ _ = _
      rewrite [Integral.definiteIntegral_add, Term.horizontal_integral,
        horizontal_integral start finish ordinate remaining]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        exact Rat.Fraction.Field.zero_add 0

/-- The accumulated actual vertical restriction integral is the same finite weighted coefficient moment. -/
theorem vertical_integral (start finish abscissa : Rational) : ∀ terms,
    Integral.definiteIntegral (vertical abscissa terms) ⟨start, 0⟩ ⟨finish, 0⟩ =
      ⟨weightedSum (Monomial.verticalMoment start finish abscissa) terms, 0⟩
  | [] => Integral.definiteIntegral_zero _ _
  | first :: remaining => by
      change Integral.definiteIntegral (Basic.add _ _) _ _ = _
      rewrite [Integral.definiteIntegral_add, Term.vertical_integral,
        vertical_integral start finish abscissa remaining]
      apply Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) + 0 = 0
        exact Rat.Fraction.Field.zero_add 0

end Terms

namespace Sparse

/-- Retain an actual horizontal restriction of this same original canonical coefficient list. -/
@[expose] def horizontal (ordinate : Rational) (polynomial : Sparse Rational 2) : CoefficientPolynomial :=
  Terms.horizontal ordinate polynomial.terms

/-- Retain an actual vertical restriction of this same original canonical coefficient list. -/
@[expose] def vertical (abscissa : Rational) (polynomial : Sparse Rational 2) : CoefficientPolynomial :=
  Terms.vertical abscissa polynomial.terms

/-- The actual horizontal restriction reads this same original sparse polynomial at the same coordinate point. -/
theorem horizontal_eval (ordinate abscissa : Rational) (polynomial : Sparse Rational 2) :
    GaussianEvaluation.eval (horizontal ordinate polynomial) ⟨abscissa, 0⟩ =
      ⟨eval (fun index => if index.val = 0 then abscissa else ordinate) polynomial, 0⟩ :=
  Terms.horizontal_eval ordinate abscissa polynomial.terms

/-- The actual vertical restriction reads this same original sparse polynomial at the same coordinate point. -/
theorem vertical_eval (abscissa ordinate : Rational) (polynomial : Sparse Rational 2) :
    GaussianEvaluation.eval (vertical abscissa polynomial) ⟨ordinate, 0⟩ =
      ⟨eval (fun index => if index.val = 0 then abscissa else ordinate) polynomial, 0⟩ :=
  Terms.vertical_eval abscissa ordinate polynomial.terms

/-- The actual horizontal polynomial restriction has its same original exact horizontal interval integral. -/
theorem horizontal_integral (start finish ordinate : Rational) (polynomial : Sparse Rational 2) :
    Integral.definiteIntegral (horizontal ordinate polynomial) ⟨start, 0⟩ ⟨finish, 0⟩ =
      ⟨horizontalIntegral start finish ordinate polynomial, 0⟩ :=
  Terms.horizontal_integral start finish ordinate polynomial.terms

/-- The actual vertical polynomial restriction has its same original exact vertical interval integral. -/
theorem vertical_integral (start finish abscissa : Rational) (polynomial : Sparse Rational 2) :
    Integral.definiteIntegral (vertical abscissa polynomial) ⟨start, 0⟩ ⟨finish, 0⟩ =
      ⟨verticalIntegral start finish abscissa polynomial, 0⟩ :=
  Terms.vertical_integral start finish abscissa polynomial.terms

end Sparse

end Purelib.Polynomial.Multivariate
