module

public import Purelib.Geometry.Plane.Metric.Curvature.Area.Sample
public import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-!
# Positive rational densities and retained physical area readings

A genuine upper-square density certificate and the original integer-floor
bracket residual give independent signed root-distance payments. Actual
Gaussian variation then compares the density's signed curvature reading
with the same saved physical observation, without assigning a square root.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {point : Point Rational}
    {admitted : metric.Admitted point}

/-- Genuine target variation and the two independent square residuals bound the actual density-to-bracket distance.

The positive rational density belongs to the first retained numeric metric
chain. The second reading is the saved observation's original determinant
bracket; its actual stage payment is derived from that same bracket.
-/
theorem density_root_difference_sq_le (sample : Sample expressions)
    (values : Values expressions point admitted) (density floor variation residual radius : Rational)
    (densityPositive : 0 < density) (floorPositive : 0 < floor)
    (variationNonnegative : 0 ≤ variation)
    (firstFloor : floor ^ 2 ≤ values.data.form.determinant)
    (lastFloor : floor ^ 2 ≤ sample.values.data.form.determinant)
    (upper : values.data.form.determinant ≤ density ^ 2)
    (residualPaid : density ^ 2 - values.data.form.determinant ≤ residual)
    (forward : values.data.form.determinant - sample.values.data.form.determinant ≤ variation)
    (backward : sample.values.data.form.determinant - values.data.form.determinant ≤ variation)
    (densityPaid : (residual + variation) / floor ≤ radius)
    (bracketPaid : ((2 * sample.values.data.form.determinant + 3) /
      ((sample.stage + 1 : Nat) : Rational) + variation) / floor ≤ radius) :
    (density - sample.bracket.upper) ^ 2 ≤ radius ^ 2 := by
  exact sample.bracket.density_difference_sq_le_of_variation values.data.form.determinant
    density floor variation residual radius densityPositive floorPositive variationNonnegative firstFloor
    lastFloor upper residualPaid forward backward densityPaid bracketPaid

/-- Actual Gaussian variation and the derived root discrepancy compare the same saved signed area reading.

The supplied upper bounds concern the original Gaussian and positive
density values. No comparison of weighted observations or integrals is
an input; the scalar product estimate derives their signed discrepancy.
-/
theorem density_reading_difference_sq_le (sample : Sample expressions)
    (values : Values expressions point admitted) (density curvatureVariation rootVariation rootBound
      curvatureBound : Rational)
    (curvatureVariationNonnegative : 0 ≤ curvatureVariation)
    (curvatureDifference : (values.curvature.gaussian - sample.values.curvature.gaussian) ^ 2 ≤ curvatureVariation)
    (rootDifference : (density - sample.bracket.upper) ^ 2 ≤ rootVariation)
    (densityBound : density ^ 2 ≤ rootBound)
    (savedCurvature : sample.values.curvature.gaussian ^ 2 ≤ curvatureBound) :
    (values.curvature.gaussian * density - sample.signed) ^ 2 ≤
      2 * (curvatureVariation * rootBound + curvatureBound * rootVariation) := by
  have firstProduct := Arithmetic.mul_le_mul_of_nonneg_right_direct curvatureDifference
    (Arithmetic.sq_nonneg_direct density)
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_left_direct densityBound curvatureVariationNonnegative
  have lastProduct := Arithmetic.mul_le_mul_of_nonneg_right_direct savedCurvature
    (Arithmetic.sq_nonneg_direct (density - sample.bracket.upper))
  have lastBound := Arithmetic.mul_le_mul_of_nonneg_left_direct rootDifference
    ((Arithmetic.sq_nonneg_direct _).trans savedCurvature)
  have paid := Bounds.Square.twice_le_twice
    (Arithmetic.add_le_add_direct (firstProduct.trans firstBound) (lastProduct.trans lastBound))
  rewrite [sample.signed_original]
  calc
    _ = ((values.curvature.gaussian - sample.values.curvature.gaussian) * density +
        sample.values.curvature.gaussian * (density - sample.bracket.upper)) ^ 2 := by
      dsimp only [reading]
      ring1
    _ ≤ 2 * (((values.curvature.gaussian - sample.values.curvature.gaussian) * density) ^ 2 +
        (sample.values.curvature.gaussian * (density - sample.bracket.upper)) ^ 2) :=
      Bounds.Square.add_sq_le_two _ _
    _ = 2 * ((values.curvature.gaussian - sample.values.curvature.gaussian) ^ 2 * density ^ 2 +
        sample.values.curvature.gaussian ^ 2 * (density - sample.bracket.upper) ^ 2) := by ring1
    _ ≤ _ := paid

namespace Sample

open Purelib.Polynomial.Multivariate (Sparse)

/-- A derived whole-cell residual bounds the actual polynomial moment against the same saved signed observation.

The original sample supplies its retained box, signed reading and positive
coordinate-area weight. The original coefficient integral evaluates the
constant moment exactly; no assigned area integral or source balance enters.
-/
theorem moment_error_sq_le (sample : Sample expressions) (polynomial : Sparse Rational 2) (bound : Rational)
    (uniform : ∀ abscissa ordinate : Rational,
      sample.box.xLower ≤ abscissa → abscissa ≤ sample.box.xUpper →
      sample.box.yLower ≤ ordinate → ordinate ≤ sample.box.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) +
        sample.signed) ^ 2 ≤ bound) :
    (Sparse.rectangleIntegral sample.box polynomial + sample.signed * sample.weight) ^ 2 ≤
      4 * bound * sample.weight ^ 2 := by
  have actual := Sparse.rectangleIntegral_sub_constant_sq_le sample.box polynomial (-sample.signed) bound (by
    intro abscissa ordinate left right lower upper
    have normalize (value signed : Rational) : (value - -signed) ^ 2 = (value + signed) ^ 2 := by ring1
    rewrite [normalize]
    exact uniform abscissa ordinate left right lower upper)
  change (_ - -sample.signed * Box.Content.boxContent sample.box) ^ 2 ≤
    4 * bound * (Box.Content.boxContent sample.box) ^ 2 at actual
  rewrite [← sample.weight_original] at actual
  exact (show _ = _ by ring1).trans_le actual

end Sample

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area
