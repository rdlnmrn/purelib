module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Affine residual on one original polynomial parameter box -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Bound two-coordinate linearization by the two original coordinate secant widths.

Both endpoints and the intermediate coordinate pivot belong to the same
box. A secant and the corresponding derivative at the starting point are
in the same original enclosure, including when either displacement is zero.
-/
public theorem affineResidual_le (model : Sparse Rational 2) (box : Box) {first last : Canonical}
    (firstInside : box.Contains first) (lastInside : box.Contains last) :
    let horizontal := ofBox model box .x
    let vertical := ofBox model box .y
    let dx := last.re - first.re
    let dy := last.im - first.im
    Fraction.abs (clipValue model last - clipValue model first -
        (dx * clipDerivative model .x first + dy * clipDerivative model .y first)) ≤
      Fraction.abs dx * horizontal.secants.width + Fraction.abs dy * vertical.secants.width := by
  let horizontal := ofBox model box .x
  let vertical := ofBox model box .y
  let corner : Canonical := ⟨last.re, first.im⟩
  let dx := last.re - first.re
  let dy := last.im - first.im
  have firstX : (axisSpan .x box).Contains first.re := ⟨firstInside.1, firstInside.2.1⟩
  have firstY : (axisSpan .y box).Contains first.im := ⟨firstInside.2.2.1, firstInside.2.2.2⟩
  have lastX : (axisSpan .x box).Contains last.re := ⟨lastInside.1, lastInside.2.1⟩
  have lastY : (axisSpan .y box).Contains last.im := ⟨lastInside.2.2.1, lastInside.2.2.2⟩
  obtain ⟨sx, sxInside, xRead⟩ := horizontal.factor firstY firstX lastX
  obtain ⟨sy, syInside, yRead⟩ := vertical.factor lastX firstY lastY
  have horizontalRead : clipValue model corner - clipValue model first = dx * sx := xRead
  have verticalRead : clipValue model last - clipValue model corner = dy * sy := yRead
  have dxPaid := Interval.Bounds.abs_sub_le_width sxInside (horizontal.derivative_inside firstInside)
  have dyPaid := Interval.Bounds.abs_sub_le_width syInside (vertical.derivative_inside firstInside)
  let ex := sx - clipDerivative model .x first
  let ey := sy - clipDerivative model .y first
  have split : clipValue model last - clipValue model first -
      (dx * clipDerivative model .x first + dy * clipDerivative model .y first) = dx * ex + dy * ey := by
    calc
      _ = (clipValue model corner - clipValue model first) + (clipValue model last - clipValue model corner) -
          (dx * clipDerivative model .x first + dy * clipDerivative model .y first) := by ring1
      _ = _ := by rw [horizontalRead, verticalRead]; dsimp only [ex, ey]; ring1
  dsimp only
  rw [split]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct dxPaid (Arithmetic.abs_nonneg_direct _))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct dyPaid (Arithmetic.abs_nonneg_direct _))

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges
