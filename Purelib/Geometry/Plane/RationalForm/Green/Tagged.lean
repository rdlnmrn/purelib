module

public import Purelib.Geometry.Plane.RationalForm
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Green
public import Purelib.RationalFunctions.Multivariate.Bounds.Affine
import Purelib.Tactic.Ring

/-! # Direct tagged Green estimates for a rational one-form -/

public section

namespace Purelib.Geometry.Plane.RationalForm.Green

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → AxisCell
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable (forms : VectorData (RationalFunction 2) 2)

/-- Read one original rational form coefficient at the given coordinate tag. -/
@[expose] def coefficientAt (component : Fin 2) (tag : Canonical) : Rational :=
  (forms.get component).eval (environment (⟨tag.re, tag.im⟩ : Point Rational))

/-- Evaluate the two original cross partials to obtain the signed curl at a coordinate tag. -/
@[expose] def curlAt : Canonical → Rational :=
  let first := (forms.get 0).derivative 1
  let second := (forms.get 1).derivative 0
  fun tag =>
    let values := environment (⟨tag.re, tag.im⟩ : Point Rational)
    second.eval values - first.eval values

/-- The direct error scale uses the original two coefficients, their positive floors and the original box lengths. -/
@[expose] def dyadicCurlScale (box : Box) (floors : VectorData Rational 2) : Rational :=
  (box.xUpper - box.xLower) * (box.yUpper - box.yLower) *
    ((forms.get 1).affineResidualScale box (floors.get 1) * (box.xUpper - box.xLower) +
      (forms.get 0).affineResidualScale box (floors.get 0) * (box.yUpper - box.yLower))

/-- The direct error scale is nonnegative on the original box. -/
theorem dyadicCurlScale_nonnegative (box : Box) (floors : VectorData Rational 2) :
    0 ≤ dyadicCurlScale forms box floors := by
  have width := Arithmetic.sub_nonneg_direct box.x_valid
  have height := Arithmetic.sub_nonneg_direct box.y_valid
  have horizontal := Arithmetic.mul_nonneg_direct ((forms.get 1).affineResidualScale_nonnegative box (floors.get 1))
    width
  have vertical := Arithmetic.mul_nonneg_direct ((forms.get 0).affineResidualScale_nonnegative box (floors.get 0))
    height
  have rates := Arithmetic.add_le_add_direct horizontal vertical
  rw [Fraction.Field.zero_add] at rates
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct width height) rates

/-- The observed uniform curl and oriented rectangle boundary differ by a geometric dyadic error.

Both coefficient remainders use the original rational functions and their
actual denominator floors on the given box. No polynomial model of either
reciprocal is constructed.
-/
theorem uniform_curl_sub_productBoundary_le (box : Box) (depth : Nat) (floors : VectorData Rational 2)
    (positive : ∀ index, 0 < floors.get index)
    (lower : ∀ index (point : Point Rational), box.Contains ⟨point.x, point.y⟩ →
      floors.get index ≤ (forms.get index).denominator.eval (environment point) ^ 2)
    (observed : Mesh.Observation (Mesh.uniform box depth) (curlAt forms)) :
    let xs := AxisCell.dyadic (⟨box.xLower, box.xUpper, box.x_valid⟩ : Data.Rat.Interval.Bounds) depth
    let ys := AxisCell.dyadic (⟨box.yLower, box.yUpper, box.y_valid⟩ : Data.Rat.Interval.Bounds) depth
    Fraction.abs (observed.total - Mesh.productBoundaryReading box xs ys
      (coefficientAt forms 0) (coefficientAt forms 1)) ≤
      dyadicCurlScale forms box floors * (1 / 2 : Rational) ^ depth := by
  let across : Data.Rat.Interval.Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
  let upright : Data.Rat.Interval.Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
  let first := forms.get 0
  let second := forms.get 1
  let h := (1 / 2 : Rational) ^ depth
  let firstPartial (tag : Canonical) := (first.derivative 1).eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
  let secondPartial (tag : Canonical) := (second.derivative 0).eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
  let xError := second.affineResidualScale box (floors.get 1) * (across.width * h)
  let yError := first.affineResidualScale box (floors.get 0) * (upright.width * h)
  have paid := Mesh.productReading_curl_sub_boundary_le box (AxisCell.dyadic_chain across depth)
    (AxisCell.dyadic_chain upright depth) (AxisCell.dyadic_ordered across depth) (AxisCell.dyadic_ordered upright depth)
    (coefficientAt forms 0) (coefficientAt forms 1) firstPartial secondPartial xError yError (by
      intro x memberX y memberY
      have left := (AxisCell.dyadic_contained across depth memberX).1
      have right := (AxisCell.dyadic_contained across depth memberX).2
      have row := (AxisCell.dyadic_contained upright depth memberY).1
      have localPaid := second.horizontal_increment_le box x.start x.finish y.start (floors.get 1)
        (AxisCell.dyadic_ordered across depth x memberX) ⟨left.1, left.2, row.1, row.2⟩
        ⟨right.1, right.2, row.1, row.2⟩ (positive 1) (lower 1)
      exact localPaid.trans_eq (by
        change second.affineResidualScale box (floors.get 1) * x.signedLength ^ 2 = x.signedLength * xError
        rw [show x.signedLength ^ 2 = x.signedLength * x.signedLength by ring1]
        conv_lhs => rw [AxisCell.dyadic_signedLength across depth memberX]
        unfold xError h
        rw [AxisCell.dyadic_signedLength across depth memberX]
        ring1)) (by
      intro x memberX y memberY
      have bottom := (AxisCell.dyadic_contained upright depth memberY).1
      have top := (AxisCell.dyadic_contained upright depth memberY).2
      have column := (AxisCell.dyadic_contained across depth memberX).1
      have localPaid := first.vertical_increment_le box x.start y.start y.finish (floors.get 0)
        (AxisCell.dyadic_ordered upright depth y memberY) ⟨column.1, column.2, bottom.1, bottom.2⟩
        ⟨column.1, column.2, top.1, top.2⟩ (positive 0) (lower 0)
      exact localPaid.trans_eq (by
        change first.affineResidualScale box (floors.get 0) * y.signedLength ^ 2 = y.signedLength * yError
        rw [show y.signedLength ^ 2 = y.signedLength * y.signedLength by ring1]
        conv_lhs => rw [AxisCell.dyadic_signedLength upright depth memberY]
        unfold yError h
        rw [AxisCell.dyadic_signedLength upright depth memberY]
        ring1))
  dsimp only
  rw [observed.uniform_total_product]
  exact paid.trans_eq (by
    dsimp only [dyadicCurlScale, xError, yError, h, across, upright, Data.Rat.Interval.Bounds.width]
    ring1)

end Purelib.Geometry.Plane.RationalForm.Green

end
