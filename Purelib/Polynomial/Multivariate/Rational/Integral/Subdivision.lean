module

public import Purelib.Polynomial.Multivariate.Rational.Integral
public import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Tactic.Ring

/-!
# Exact polynomial moments across retained box cuts

The original finite monomial FTC telescopes across the supplied rational
coordinate cuts. The same sparse coefficient sum transports that scalar
identity to whole rectangle moments, including zero-width cells. No source,
area interpretation or approximation relation is assumed.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Ascending.Rational

/-- A genuine vertical coordinate cut partitions the same original polynomial rectangle moment exactly. -/
theorem rectangleIntegral_vertical (box : Box) (cut : Rational)
    (inside : box.xLower ≤ cut ∧ cut ≤ box.xUpper) (polynomial : Sparse Rational 2) :
    rectangleIntegral box polynomial = rectangleIntegral (box.verticalLeft cut inside) polynomial +
      rectangleIntegral (box.verticalRight cut inside) polynomial := by
  have scalar (first last vertical : Rational) : (first + last) * vertical =
      first * vertical + last * vertical := by ring1
  have weights := weightedSum_congr polynomial (Monomial.rectangleMoment box)
    (fun monomial => Monomial.rectangleMoment (box.verticalLeft cut inside) monomial +
      Monomial.rectangleMoment (box.verticalRight cut inside) monomial) (by
        intro monomial
        change Integral.moment (monomial.exponent 0) box.xLower box.xUpper *
          Integral.moment (monomial.exponent 1) box.yLower box.yUpper =
            Integral.moment (monomial.exponent 0) box.xLower cut *
              Integral.moment (monomial.exponent 1) box.yLower box.yUpper +
            Integral.moment (monomial.exponent 0) cut box.xUpper *
              Integral.moment (monomial.exponent 1) box.yLower box.yUpper
        rewrite [Integral.moment_concat (monomial.exponent 0) box.xLower cut box.xUpper]
        exact scalar _ _ _)
  exact weights.trans (weightedSum_add_weights polynomial _ _)

/-- A genuine horizontal coordinate cut partitions the same original polynomial moment with its supplied children. -/
theorem rectangleIntegral_horizontal (box : Box) (cut : Rational)
    (inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper) (polynomial : Sparse Rational 2) :
    rectangleIntegral box polynomial = rectangleIntegral (box.horizontalLower cut inside) polynomial +
      rectangleIntegral (box.horizontalUpper cut inside) polynomial := by
  have scalar (horizontal first last : Rational) : horizontal * (first + last) =
      horizontal * first + horizontal * last := by ring1
  have weights := weightedSum_congr polynomial (Monomial.rectangleMoment box)
    (fun monomial => Monomial.rectangleMoment (box.horizontalLower cut inside) monomial +
      Monomial.rectangleMoment (box.horizontalUpper cut inside) monomial) (by
        intro monomial
        change Integral.moment (monomial.exponent 0) box.xLower box.xUpper *
          Integral.moment (monomial.exponent 1) box.yLower box.yUpper =
            Integral.moment (monomial.exponent 0) box.xLower box.xUpper *
              Integral.moment (monomial.exponent 1) box.yLower cut +
            Integral.moment (monomial.exponent 0) box.xLower box.xUpper *
              Integral.moment (monomial.exponent 1) cut box.yUpper
        rewrite [Integral.moment_concat (monomial.exponent 1) box.yLower cut box.yUpper]
        exact scalar _ _ _)
  exact weights.trans (weightedSum_add_weights polynomial _ _)

/-- Two genuine coordinate cuts give the original ordered four-child moment partition.

The child order is lower-left, lower-right, upper-left, upper-right.
Both cuts and all interval bounds are the supplied original witnesses;
the equality follows only from their finite coefficient moment FTC.
-/
theorem rectangleIntegral_quarters (box : Box) (xCut yCut : Rational)
    (xInside : box.xLower ≤ xCut ∧ xCut ≤ box.xUpper)
    (yInside : box.yLower ≤ yCut ∧ yCut ≤ box.yUpper) (polynomial : Sparse Rational 2) :
    rectangleIntegral box polynomial =
      rectangleIntegral ((box.verticalLeft xCut xInside).horizontalLower yCut yInside) polynomial +
        rectangleIntegral ((box.verticalRight xCut xInside).horizontalLower yCut yInside) polynomial +
        rectangleIntegral ((box.verticalLeft xCut xInside).horizontalUpper yCut yInside) polynomial +
        rectangleIntegral ((box.verticalRight xCut xInside).horizontalUpper yCut yInside) polynomial := by
  rewrite [rectangleIntegral_vertical box xCut xInside polynomial,
    rectangleIntegral_horizontal (box.verticalLeft xCut xInside) yCut yInside polynomial,
    rectangleIntegral_horizontal (box.verticalRight xCut xInside) yCut yInside polynomial]
  have scalar (first second third fourth : Rational) :
      (first + third) + (second + fourth) = first + second + third + fourth := by ring1
  exact scalar _ _ _ _

end Purelib.Polynomial.Multivariate.Sparse
