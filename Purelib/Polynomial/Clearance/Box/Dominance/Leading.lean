module

import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.Ring

import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Geometry.Rational.Box.Subdivision
public import Purelib.Polynomial.Clearance.Box.Dominance.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.LeadingDominance
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Coefficients.LeadingSplit
import Purelib.Polynomial.Dense.Gaussian.Coefficients.Tail
import Mathlib.Order.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense

open Purelib.Polynomial.Dense.Gaussian.Bounds

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial

/-!
# Retained leading-term dominance on rational square boundaries

The original computed margins and radial norm estimates form boundary
certificates for the same leading monomial and lower coefficient tail.
-/

namespace Purelib.Polynomial.Clearance.Box.Dominance.Leading

/-- The boundary estimates certify one retained quantitative dominance margin.

The retained margin is the computed leading-term gap. Its positivity
and the pointwise boundary quadrance estimates certify the original
leading monomial and lower-tail polynomial on the same box. -/
@[expose] public def largeSquare_boundaryNormDominance
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} (degreePositive : 0 < p.natDegree) :
    Basic.BoundaryNormDominance
      (Gaussian.Coefficients.LeadingSplit.leadingMonomial p)
        (Gaussian.Coefficients.Tail.lowerTermsPolynomial p) (RootRadius.Box.largeSquareBox
        p) where
  margin := LeadingDominance.largeSquareDominanceMargin p
  positive := LeadingDominance.largeSquareDominanceMargin_pos degreePositive
  lower := by
    intro z boundary
    have bounds := RootRadius.Box.largeSquare_boundary_norm_bounds boundary
    have estimate := LeadingDominance.largeSquare_radial_dominance_margin degreePositive bounds.1
      bounds.2
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using estimate

/-- Quantitative leading-term dominance on a common positive symmetric
square.

The supplied symmetric radius is at least the coefficient-computed
radius. The record retains its computed margin and both original
polynomials, together with the bound at every boundary point. -/
@[expose] public def symmetric_boundaryNormDominance
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} (degreePositive : 0 < p.natDegree)
    {radius : Fraction.Rational}
    (radiusLe : RootRadius.denseLargeSquareRadius p ≤ radius) :
    Basic.BoundaryNormDominance
      (Gaussian.Coefficients.LeadingSplit.leadingMonomial p)
        (Gaussian.Coefficients.Tail.lowerTermsPolynomial p)
      (Box.symmetric radius
        ((RootRadius.denseLargeSquareRadius_pos p).trans_le radiusLe).le) where
  margin := LeadingDominance.symmetricDominanceMargin p radius
  positive := LeadingDominance.symmetricDominanceMargin_pos degreePositive radiusLe
  lower := by
    intro z boundary
    have bounds := Box.Square.Symmetric.Norm.symmetric_boundary_norm_bounds
      ((RootRadius.denseLargeSquareRadius_pos p).trans_le radiusLe).le boundary
    have estimate := LeadingDominance.symmetric_radial_dominance_margin degreePositive radiusLe
      bounds.1 bounds.2
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using estimate

section Exterior

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- A finite positive quadrance allowance outside the original root square in a supplied actual ambient.

The original leading dominance margin and one leading-polynomial box
majorant determine the numerical bound. Its positive value is uniform
on the part of the supplied box outside the original root square.
-/
public def exteriorClearanceBound (p : CoefficientPolynomial) (ambient : Box) : Fraction.Rational :=
  LeadingDominance.largeSquareDominanceMargin p ^ 2 /
    (4 * Bounds.Box.denseEvalNormMajorant (Gaussian.Coefficients.LeadingSplit.leadingMonomial p) ambient)

/-- The exterior quadrance allowance is strictly positive for the original positive-degree polynomial. -/
public theorem exteriorClearanceBound_positive {p : CoefficientPolynomial} (degreePositive : 0 < p.natDegree)
    (ambient : Box) : 0 < exteriorClearanceBound p ambient :=
  Fraction.Order.Field.div_pos_direct
    (Order.Arithmetic.pow_pos_direct (LeadingDominance.largeSquareDominanceMargin_pos degreePositive) 2)
    (Order.Arithmetic.mul_pos_direct (by decide)
      (Bounds.Box.denseEvalNormMajorant_pos _ _))

/-- Every actual point outside the root square in the supplied ambient obeys the same retained exterior allowance.

The uniform radial margin and actual leading-polynomial box majorant are
combined through the original Gaussian sum lower bound. The leading/lower
split reads the same normalized polynomial and then its original value.
-/
public theorem exterior_lower {p : CoefficientPolynomial} (degreePositive : 0 < p.natDegree)
    {ambient : Box} {point : Canonical} (inside : ambient.Contains point)
    (outside : RootRadius.denseLargeSquareRadius p ^ 2 ≤ Gaussian.Norm.Basic.normSq point) :
    exteriorClearanceBound p ambient ≤ Gaussian.Norm.Basic.normSq (p.eval point) := by
  let leading := Gaussian.Coefficients.LeadingSplit.leadingMonomial p
  let tail := Gaussian.Coefficients.Tail.lowerTermsPolynomial p
  let margin := LeadingDominance.largeSquareDominanceMargin p
  have marginPositive : 0 < margin := LeadingDominance.largeSquareDominanceMargin_pos degreePositive
  have gap := LeadingDominance.exterior_radial_dominance_margin degreePositive outside
  have leadingPositive : 0 < Gaussian.Norm.Basic.normSq (leading.eval point) := by
    have difference := Order.Arithmetic.sub_le_sub_left_direct
      (Gaussian.Norm.Basic.normSq_nonneg (tail.eval point)) (Gaussian.Norm.Basic.normSq (leading.eval point))
    have normalized : Gaussian.Norm.Basic.normSq (leading.eval point) - 0 =
        Gaussian.Norm.Basic.normSq (leading.eval point) := by ring1
    exact marginPositive.trans_le (gap.trans (difference.trans_eq normalized))
  have upper := Bounds.Box.normSq_eval_le_denseEvalNormMajorant leading inside
  have denominatorPositive : 0 < 4 * Gaussian.Norm.Basic.normSq (leading.eval point) :=
    Order.Arithmetic.mul_pos_direct (by decide) leadingPositive
  have denominatorBound := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    upper (by decide : (0 : Fraction.Rational) ≤ 4)
  have paid := Fraction.Order.Field.div_le_div_of_nonneg_left_direct
    (Order.Arithmetic.pow_nonneg_direct marginPositive.le 2) denominatorPositive denominatorBound
  have lower := Gaussian.Norm.Bounds.normSq_add_lower_of_gap marginPositive gap
  have split := congrArg (fun value : CoefficientPolynomial => value.eval point)
    (Gaussian.Coefficients.LeadingSplit.leadingMonomial_add_lowerTerms_eq_normalize degreePositive)
  have valueRead : leading.eval point + tail.eval point = p.eval point :=
    (Dense.Basic.DensePolynomial.eval_add leading tail point).symm.trans
      (split.trans (Dense.Basic.DensePolynomial.eval_normalize p point))
  exact paid.trans (lower.trans_eq (congrArg Gaussian.Norm.Basic.normSq valueRead))

end Exterior

end Purelib.Polynomial.Clearance.Box.Dominance.Leading
