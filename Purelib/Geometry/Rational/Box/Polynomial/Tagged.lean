module
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-!
# Actual tagged readings and polynomial moments

A tag is retained with its original box. The weighted reading evaluates the
supplied source at that tag; residual and local variation evidence compare
it to the same polynomial's exact coefficient moment.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- An actual point in the original closed rational box. -/
structure Tagged (box : Box) where
  /-- The retained sampling point. -/
  point : Canonical
  /-- The sampling point lies in the original box. -/
  inside : box.Contains point

constructive_injectivity Tagged

namespace Tagged

/-- The original signed source reading weighted by the box's exact content. -/
@[expose] def reading {box : Box} (tag : Tagged box) (source : Canonical → Rational) : Rational :=
  source tag.point * Box.Content.boxContent box

/-- Genuine source variation and residuals control the actual tagged reading against a polynomial moment.

The variation compares the source at each original box point with its
reading at the retained tag. The residual compares that same source with
the supplied polynomial at each point. No moment equality is assumed.
-/
theorem moment_error_sq_le {box : Box} (tag : Tagged box) (source : Canonical → Rational)
    (polynomial : Sparse Rational 2) (residualBound variationBound : Rational)
    (residual : ∀ point : Canonical, box.Contains point →
      (source point - polynomial.eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤ residualBound)
    (variation : ∀ point : Canonical, box.Contains point →
      (source point - source tag.point) ^ 2 ≤ variationBound) :
    (Sparse.rectangleIntegral box polynomial - tag.reading source) ^ 2 ≤
      8 * (residualBound + variationBound) * Box.Content.boxContent box ^ 2 := by
  have paid := Sparse.rectangleIntegral_sub_constant_sq_le box polynomial (source tag.point)
    (2 * (residualBound + variationBound)) (by
      intro abscissa ordinate left right bottom top
      let point : Canonical := ⟨abscissa, ordinate⟩
      have inside : box.Contains point := ⟨left, right, bottom, top⟩
      have summed := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (residual point inside) (variation point inside))
        (by decide : (0 : Rational) ≤ 2)
      calc
        _ = (-(source point - polynomial.eval
            (fun component => if component.val = 0 then point.re else point.im)) +
          (source point - source tag.point)) ^ 2 := by ring1
        _ ≤ 2 * ((-(source point - polynomial.eval
            (fun component => if component.val = 0 then point.re else point.im))) ^ 2 +
          (source point - source tag.point) ^ 2) := Bounds.Square.add_sq_le_two _ _
        _ = 2 * ((source point - polynomial.eval
            (fun component => if component.val = 0 then point.re else point.im)) ^ 2 +
          (source point - source tag.point) ^ 2) := by ring1
        _ ≤ _ := summed)
  change (Sparse.rectangleIntegral box polynomial - tag.reading source) ^ 2 ≤
    4 * (2 * (residualBound + variationBound)) * Box.Content.boxContent box ^ 2 at paid
  calc
    _ ≤ _ := paid
    _ = _ := by ring1

end Tagged
end Purelib.Geometry.Rational.Box.PolynomialBoundary

end
