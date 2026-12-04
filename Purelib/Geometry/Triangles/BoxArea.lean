module

public import Purelib.Geometry.Rational.Box.Dimensions
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed triangle area in a rational box -/

namespace Purelib.Geometry.Triangles.BoxArea

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)

/-- The difference of two points in a closed rational interval is bounded by its width. -/
private theorem interval_difference (lo hi x y : Rational)
    (xl : lo ≤ x) (xu : x ≤ hi) (yl : lo ≤ y) (yu : y ≤ hi) :
    Fraction.abs (x - y) ≤ hi - lo := by
  change max (x - y) (-(x - y)) ≤ hi - lo
  apply Basic.max_le
  · exact Arithmetic.sub_le_sub_direct xu yl
  · have h := Arithmetic.sub_le_sub_direct yu xl
    have eq : -(x - y) = y - x := by ring1
    rw [eq]
    exact h

/-- The absolute signed area of any three original points in a closed box is at most its content.

The bound retains the ordered vertices and the original signed determinant. It applies
also to reversed orientation, coincident vertices and zero-width boxes. -/
public theorem abs_coordinateTriangleArea_le (box : Box) (first second third : Canonical)
    (hfirst : box.Contains first) (hsecond : box.Contains second) (hthird : box.Contains third) :
    Fraction.abs (coordinateTriangleArea first second third) ≤ box.widthX * box.widthY := by
  have x₂ := interval_difference box.xLower box.xUpper second.re first.re
    hsecond.1 hsecond.2.1 hfirst.1 hfirst.2.1
  have x₃ := interval_difference box.xLower box.xUpper third.re first.re
    hthird.1 hthird.2.1 hfirst.1 hfirst.2.1
  have y₂ := interval_difference box.yLower box.yUpper second.im first.im
    hsecond.2.2.1 hsecond.2.2.2 hfirst.2.2.1 hfirst.2.2.2
  have y₃ := interval_difference box.yLower box.yUpper third.im first.im
    hthird.2.2.1 hthird.2.2.2 hfirst.2.2.1 hfirst.2.2.2
  change Fraction.abs (second.re - first.re) ≤ box.widthX at x₂
  change Fraction.abs (third.re - first.re) ≤ box.widthX at x₃
  change Fraction.abs (second.im - first.im) ≤ box.widthY at y₂
  change Fraction.abs (third.im - first.im) ≤ box.widthY at y₃
  have p := Arithmetic.mul_le_mul_direct x₂ y₃
    (Arithmetic.abs_nonneg_direct _) box.widthX_nonneg
  have q := Arithmetic.mul_le_mul_direct x₃ y₂
    (Arithmetic.abs_nonneg_direct _) box.widthX_nonneg
  have det : Fraction.abs ((second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re)) ≤
      box.widthX * box.widthY + box.widthX * box.widthY := by
    calc
      _ = Fraction.abs ((second.re - first.re) * (third.im - first.im) +
          -((second.im - first.im) * (third.re - first.re))) := by congr 1
      _ ≤ Fraction.abs ((second.re - first.re) * (third.im - first.im)) +
          Fraction.abs (-((second.im - first.im) * (third.re - first.re))) :=
        Bounds.Abs.abs_add_le_direct _ _
      _ = Fraction.abs (second.re - first.re) * Fraction.abs (third.im - first.im) +
          Fraction.abs (third.re - first.re) * Fraction.abs (second.im - first.im) := by
        rw [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
        ring1
      _ ≤ _ := Arithmetic.add_le_add_direct p q
  have half : (0 : Rational) ≤ (2 : Rational)⁻¹ := by decide
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct det half
  have halfAbs : Fraction.abs ((2 : Rational)⁻¹) = (2 : Rational)⁻¹ :=
    Bounds.Abs.abs_of_nonnegative half
  unfold coordinateTriangleArea
  rw [Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct, halfAbs]
  apply scaled.trans_eq
  calc
    _ = (box.widthX * box.widthY) * (2 * (2 : Rational)⁻¹) := by ring1
    _ = box.widthX * box.widthY := by
      rw [show (2 : Rational) * 2⁻¹ = 1 by decide]
      ring1

end Purelib.Geometry.Triangles.BoxArea
