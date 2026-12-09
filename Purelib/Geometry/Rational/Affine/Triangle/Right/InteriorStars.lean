module

public import Purelib.Geometry.Rational.Affine.Triangle.Right
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Interior stars at a saved east and north triangle

The southeast half of a proper rectangle admits three successive interior
insertions at the original east, north, and center points. The middle
face of the last insertion is the positive east and north triangle in
cyclic order. No corner on the original boundary is moved.
-/

namespace Purelib.Geometry.Rational.Affine.Triangle.Right

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian

/-- The three original directed sides have a strictly positive determinant at the displayed point. -/
@[expose] public def StrictInterior (first second third point : Canonical) : Prop :=
  0 < Triangle.determinant first second point ∧
    0 < Triangle.determinant second third point ∧ 0 < Triangle.determinant third first point

/-- The east, north and center insertions use strict interior points of the original nested stars. -/
@[expose] public def NestedStarInterior (first second third center east north : Canonical) : Prop :=
  StrictInterior first second third east ∧
    StrictInterior third first east north ∧ StrictInterior first east north center

/-- Transport the same three insertions across the reads of their original coordinates. -/
public theorem NestedStarInterior.of_readbacks {first second third center east north canonicalFirst canonicalSecond
    canonicalThird canonicalEast canonicalNorth : Canonical}
    (firstRead : first = canonicalFirst) (secondRead : second = canonicalSecond)
    (thirdRead : third = canonicalThird) (eastRead : east = canonicalEast) (northRead : north = canonicalNorth)
    (inside : NestedStarInterior canonicalFirst canonicalSecond canonicalThird center canonicalEast canonicalNorth) :
    NestedStarInterior first second third center east north := by
  cases firstRead
  cases secondRead
  cases thirdRead
  cases eastRead
  cases northRead
  exact inside

/-- The three nested stars at the saved east, north and center vertices use strict original interior points. -/
public theorem interiorStars (box : Box) (proper : box.Proper) (center : Canonical)
    {step : Fraction.Rational} (positive : 0 < step)
    (centerInside : box.Contains center) (eastInside : box.Contains (east center step))
    (northInside : box.Contains (north center step))
    (centerStrict : StrictInterior (Corners.lowerLeft box) (Corners.lowerRight box) (Corners.upperRight box) center)
    (eastStrict :
      StrictInterior (Corners.lowerLeft box) (Corners.lowerRight box) (Corners.upperRight box) (east center step))
    (northStrict :
      StrictInterior (Corners.lowerLeft box) (Corners.lowerRight box) (Corners.upperRight box) (north center step)) :
    NestedStarInterior (Corners.lowerLeft box) (Corners.lowerRight box) (Corners.upperRight box)
      center (east center step) (north center step) := by
  have width := Arithmetic.sub_pos_direct proper.1
  have height := Arithmetic.sub_pos_direct proper.2
  have yPositive : 0 < center.im - box.yLower := by
    have bottom : Triangle.determinant (Corners.lowerLeft box) (Corners.lowerRight box) center =
        (box.xUpper - box.xLower) * (center.im - box.yLower) := by
      unfold Triangle.determinant Corners.lowerLeft Corners.lowerRight Components.Basic.point
      ring1
    exact Arithmetic.pos_of_mul_pos_right_direct (centerStrict.1.trans_eq bottom) width.le
  have xPositive : 0 < center.re - box.xLower := by
    have diagonal : Triangle.determinant (Corners.upperRight box) (Corners.lowerLeft box) center =
        (box.yUpper - box.yLower) * (center.re - box.xLower) -
          (box.xUpper - box.xLower) * (center.im - box.yLower) := by
      unfold Triangle.determinant Corners.upperRight Corners.lowerLeft Components.Basic.point
      ring1
    have productNonnegative := Arithmetic.mul_nonneg_direct width.le yPositive.le
    have below := Arithmetic.sub_le_sub_left_direct productNonnegative
      ((box.yUpper - box.yLower) * (center.re - box.xLower))
    have productPositive : 0 < (box.yUpper - box.yLower) * (center.re - box.xLower) :=
      (centerStrict.2.2.trans_eq diagonal).trans_le (below.trans_eq (by ring1))
    exact Arithmetic.pos_of_mul_pos_right_direct productPositive height.le
  have high : 0 < box.yUpper - center.im := by
    apply Arithmetic.sub_pos_direct
    have advanced : center.im < center.im + step :=
      (show center.im = center.im + 0 by ring1).trans_lt
        (Arithmetic.add_lt_add_left_direct positive center.im)
    exact advanced.trans_le northInside.2.2.2
  have horizontal : 0 ≤ box.xUpper - (center.re + step) :=
    Arithmetic.sub_nonneg_direct eastInside.2.1
  have angled : 0 < center.re + step - box.xLower + (center.im - box.yLower) := by
    have sum := Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.sub_nonneg_direct centerInside.1) positive
    have shifted : 0 < center.re + step - box.xLower := sum.trans_eq (by ring1)
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct shifted yPositive.le
  refine ⟨eastStrict, ⟨northStrict.2.2, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have reading : Triangle.determinant (Corners.lowerLeft box) (east center step) (north center step) =
        step * (center.re + step - box.xLower + (center.im - box.yLower)) := by
      unfold Triangle.determinant Corners.lowerLeft east north Components.Basic.point
      ring1
    exact (Arithmetic.mul_pos_direct positive angled).trans_eq reading.symm
  · have reading : Triangle.determinant (east center step) (Corners.upperRight box) (north center step) =
        step * (box.xUpper - (center.re + step) + (box.yUpper - center.im)) := by
      unfold Triangle.determinant east Corners.upperRight north Components.Basic.point
      ring1
    exact (Arithmetic.mul_pos_direct positive
      (Arithmetic.add_pos_of_nonneg_of_pos_direct horizontal high)).trans_eq reading.symm
  · have reading : Triangle.determinant (Corners.lowerLeft box) (east center step) center =
        step * (center.im - box.yLower) := by
      unfold Triangle.determinant Corners.lowerLeft east Components.Basic.point
      ring1
    exact (Arithmetic.mul_pos_direct positive yPositive).trans_eq reading.symm
  · have reading : Triangle.determinant (east center step) (north center step) center =
        step * step := by
      unfold Triangle.determinant east north Components.Basic.point
      ring1
    exact (Arithmetic.mul_pos_direct positive positive).trans_eq reading.symm
  · have reading : Triangle.determinant (north center step) (Corners.lowerLeft box) center =
        step * (center.re - box.xLower) := by
      unfold Triangle.determinant north Corners.lowerLeft Components.Basic.point
      ring1
    exact (Arithmetic.mul_pos_direct positive xPositive).trans_eq reading.symm

end Purelib.Geometry.Rational.Affine.Triangle.Right
