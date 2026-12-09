module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Polynomial.Dense.Gaussian.PowerSum
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-!
# The original mixed rows at a supplied finite reciprocal polynomial

Every saved denominator-row occurrence contributes its own positive
reciprocal power. The finite dense sum retains those rows and all cross
terms. Its original dense antiderivative and box remainder certificate
are constructed from that SAME polynomial value.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector curve.differentialDimension}

/-- Form the ordered dense sum of the same saved rows times a supplied reciprocal polynomial's positive powers. -/
def reciprocalPolynomial (rows : curve.RowPolynomials coefficients) (inverse : CoefficientPolynomial) :
    CoefficientPolynomial :=
  PowerSum.polynomial rows.val inverse

/-- The retained dense mixed sum evaluates as every same original row and reciprocal-power occurrence. -/
theorem reciprocalPolynomial_eval (rows : curve.RowPolynomials coefficients) (inverse : CoefficientPolynomial)
    (point : Canonical) :
    (rows.reciprocalPolynomial inverse).eval point =
      sumFin (fun index => (rows.val index).eval point * inverse.eval point ^ (index.val + 1)) :=
  by exact PowerSum.eval rows.val inverse point

/-- The original saved row box bounds and finite power slopes compute a uniform mixed reciprocal-error multiplier. -/
@[expose] def reciprocalVariationBound (rows : curve.RowPolynomials coefficients) (box : Box)
    (radius : Fraction.Rational) : Fraction.Rational :=
  PowerSum.variationBound rows.val box radius

/-- The same finite mixed reciprocal-error multiplier is nonnegative, including an empty row family. -/
theorem reciprocalVariationBound_nonnegative (rows : curve.RowPolynomials coefficients) (box : Box)
    (radius : Fraction.Rational) (radiusNonnegative : 0 ≤ radius) :
    0 ≤ rows.reciprocalVariationBound box radius :=
  by exact PowerSum.variationBound_nonnegative rows.val box radius radiusNonnegative

/-- The complete mixed sum retains a quantitative error bound against one supplied reciprocal reading.

Both reciprocal values have the same supplied disk bound. Every saved
row occurrence is multiplied by its original positive-power slope, and
the finite sum bound controls only the error; the actual coefficient
sum is unchanged and retains all mixed cross terms.
-/
theorem reciprocalPolynomial_error (rows : curve.RowPolynomials coefficients)
    (inverse : CoefficientPolynomial) (box : Box) (radius : Fraction.Rational)
    (radiusNonnegative : 0 ≤ radius) (bound : Fraction.Rational)
    (bound_eq : bound = rows.reciprocalVariationBound box radius)
    (point reading : Canonical) (inside : box.Contains point)
    (inverseBound : normSq (inverse.eval point) ≤ radius) (readingBound : normSq reading ≤ radius) :
    normSq ((rows.reciprocalPolynomial inverse).eval point -
      sumFin (fun index => (rows.val index).eval point * reading ^ (index.val + 1))) ≤
        bound * normSq (inverse.eval point - reading) := by
  exact PowerSum.error rows.val inverse box radius radiusNonnegative bound bound_eq
    point reading inside inverseBound readingBound

/-- Two independently retained reciprocal polynomials have the original complete saved-row gap.

The two coefficient values retain their own exact polynomial readbacks.
Only the actual common point, saved rows and displayed reciprocal disk
bound are shared; no face, leaf, model or sheet parent is identified.
-/
theorem reciprocalPolynomial_gap_le (rows : curve.RowPolynomials coefficients)
    (leftInverse rightInverse leftPolynomial rightPolynomial : CoefficientPolynomial)
    (left_eq : leftPolynomial = rows.reciprocalPolynomial leftInverse)
    (right_eq : rightPolynomial = rows.reciprocalPolynomial rightInverse)
    (box : Box) (radius : Fraction.Rational) (radiusNonnegative : 0 ≤ radius)
    (bound : Fraction.Rational) (bound_eq : bound = rows.reciprocalVariationBound box radius)
    (point : Canonical) (inside : box.Contains point)
    (leftBound : normSq (leftInverse.eval point) ≤ radius)
    (rightBound : normSq (rightInverse.eval point) ≤ radius) :
    normSq (leftPolynomial.eval point - rightPolynomial.eval point) ≤
      bound * normSq (leftInverse.eval point - rightInverse.eval point) := by
  exact PowerSum.gap_le rows.val leftInverse rightInverse leftPolynomial rightPolynomial
    left_eq right_eq box radius radiusNonnegative bound bound_eq point inside leftBound rightBound

/-- Retain the actual mixed reciprocal polynomial and its original dense primitive at the same derivative owner. -/
def prepareReciprocalPrimitive (rows : curve.RowPolynomials coefficients) (inverse : CoefficientPolynomial)
    (box : Box) :
    (polynomial : {p : CoefficientPolynomial // p = rows.reciprocalPolynomial inverse}) ×
      Primitive.Certificate.DensePrimitive polynomial.val box :=
  by exact PowerSum.preparePrimitive rows.val inverse box

/-- The original affine API reads the shared reciprocal operation on its SAME saved polynomial vector. -/
theorem reciprocalPolynomial_values (rows : curve.RowPolynomials coefficients) (inverse : CoefficientPolynomial) :
    rows.reciprocalPolynomial inverse = PowerSum.polynomial rows.val inverse := by rfl

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
