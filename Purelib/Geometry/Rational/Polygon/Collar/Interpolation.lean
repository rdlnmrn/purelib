module

public import Purelib.Geometry.Rational.Polygon.Collar
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Affine interpolation of original collar offsets -/

public section

namespace Purelib.Geometry.Rational.Polygon.Collar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Affine

/-- Interpolating two widths follows the same original offset ray.

The source and direction remain fixed. No parameter bounds are needed for
this scalar identity; positivity and payment can be supplied separately.
-/
theorem point_line_width (source direction : Canonical) (first last time : Fraction.Rational) :
    line (point source direction first) (point source direction last - point source direction first) time =
      point source direction (first + time * (last - first)) := by
  rewrite [point_read, point_read, point_read]
  apply Basic.ext <;>
    simp only [line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- Interpolating two offsets interpolates their original sources and directions at the same width.

The two endpoint offsets use one common width. Their whole affine chord
is the offset of the corresponding source chord by the interpolated direction.
-/
theorem point_line (first last firstDirection lastDirection : Canonical) (width time : Fraction.Rational) :
    line (point first firstDirection width) (point last lastDirection width - point first firstDirection width) time =
      point (line first (last - first) time) (line firstDirection (lastDirection - firstDirection) time) width := by
  rewrite [point_read, point_read, point_read]
  apply Basic.ext <;>
    simp only [line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- Projection of an interpolated direction is the same scalar interpolation of the original projections. -/
theorem projection_direction_line (first last firstDirection lastDirection : Canonical)
    (time : Fraction.Rational) :
    projection first last (line firstDirection (lastDirection - firstDirection) time) =
      projection first last firstDirection +
        time * (projection first last lastDirection - projection first last firstDirection) := by
  simp only [projection, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
    Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  ring1

/-- A corner determinant times the direction's imaginary coordinate is the difference
of its weighted projections.

The incoming and outgoing real displacements weight the same original
direction's two projections. Their difference cancels its real component,
retaining the corner's signed determinant without a division or sign assumption.
-/
theorem determinant_mul_im (first middle last direction : Canonical) :
    Triangle.determinant first middle last * direction.im =
      (middle.re - first.re) * projection middle last direction -
        (last.re - middle.re) * projection first middle direction := by
  simp only [Triangle.determinant, projection]
  ring1

/-- Zero width reads the original source for every retained direction. -/
theorem point_zero (source direction : Canonical) : point source direction 0 = source := by
  rewrite [point_read]
  apply Basic.ext <;> dsimp only <;> ring1

/-- Negating the direction is the same offset as negating its scalar width. -/
theorem point_neg_direction (source direction : Canonical) (width : Fraction.Rational) :
    point source (-direction) width = point source direction (-width) := by
  rewrite [point_read, point_read]
  apply Basic.ext <;> simp only [Basic.neg_re, Basic.neg_im] <;> ring1

/-- Opposite offsets have their original source as their exact common center. -/
theorem point_pair_centered (source direction : Canonical) (width : Fraction.Rational) :
    point source direction width + point source (-direction) width = source + source := by
  rewrite [point_read, point_read]
  apply Basic.ext <;> simp only [Basic.add_re, Basic.add_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- Interpolating the opposite offsets negates the same interpolated original direction. -/
theorem point_line_neg (first last firstDirection lastDirection : Canonical) (width time : Fraction.Rational) :
    line (point first (-firstDirection) width)
        (point last (-lastDirection) width - point first (-firstDirection) width) time =
      point (line first (last - first) time) (-(line firstDirection (lastDirection - firstDirection) time)) width := by
  rewrite [point_read, point_read, point_read]
  apply Basic.ext <;>
    simp only [line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      Basic.neg_re, Basic.neg_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- The two offsets of any point on an original supporting line have opposite signed edge readings.

The scalar readings are the same width times the original direction's
forward projection. The affine parameter is arbitrary; closed-edge bounds
are needed only when using a geometric intersection certificate.
-/
theorem point_line_determinants (first last direction : Canonical) (width parameter : Fraction.Rational) :
    Triangle.determinant first last (point (line first (last - first) parameter) direction width) =
      -(width * projection first last direction) ∧
    Triangle.determinant first last (point (line first (last - first) parameter) (-direction) width) =
      width * projection first last direction := by
  constructor <;> rewrite [point_read] <;>
    simp only [Triangle.determinant, projection, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- The side reading of an offset is the original reading minus its width-weighted edge projection. -/
theorem determinant_point (first last source direction : Canonical) (width : Fraction.Rational) :
    Triangle.determinant first last (point source direction width) =
      Triangle.determinant first last source - width * projection first last direction := by
  rewrite [point_read]
  simp only [Triangle.determinant, projection]
  ring1

open Purelib.Data.Rat.Fraction.Order

/-- A strictly negative side reading remains negative at every sufficiently small nonnegative offset width.

The nonnegative part of the negated edge projection bounds every possible
increase of the original reading. One positive rational request pays that
same slope for the complete smaller-width interval, including width zero.
-/
theorem exists_width_negative_side (first last source direction : Canonical)
    (negative : Triangle.determinant first last source < 0) :
    ∃ allowance : Fraction.Rational, 0 < allowance ∧
      ∀ width : Fraction.Rational, 0 ≤ width → width ≤ allowance →
        Triangle.determinant first last (point source direction width) < 0 := by
  let cost := max (0 : Fraction.Rational) (-projection first last direction)
  let target := -Triangle.determinant first last source
  let allowance := min (1 : Fraction.Rational) (target / (cost + 1))
  have costNonnegative : 0 ≤ cost := Basic.le_max_left _ _
  have targetPositive : 0 < target := by
    have reversed := Arithmetic.neg_lt_neg_direct negative
    simpa only [_root_.neg_zero] using reversed
  have denominatorPositive : 0 < cost + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct costNonnegative (by decide)
  have allowancePositive : 0 < allowance :=
    Basic.lt_min (by decide) (Field.div_pos_direct targetPositive denominatorPositive)
  have paid : cost * allowance < target := Field.mul_min_one_div_lt costNonnegative targetPositive
  refine ⟨allowance, allowancePositive, ?_⟩
  intro width widthNonnegative bounded
  have slopeBound : width * (-projection first last direction) ≤ cost * allowance := by
    calc
      _ ≤ width * cost := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _) widthNonnegative
      _ ≤ allowance * cost := Arithmetic.mul_le_mul_of_nonneg_right_direct bounded costNonnegative
      _ = cost * allowance := Fraction.Field.mul_comm _ _
  have increaseSmall : width * (-projection first last direction) < target :=
    ⟨Basic.le_trans _ _ _ slopeBound paid.1,
      fun reverse => paid.2 (Basic.le_trans _ _ _ reverse slopeBound)⟩
  calc
    Triangle.determinant first last (point source direction width) =
        Triangle.determinant first last source - width * projection first last direction :=
      determinant_point first last source direction width
    _ = Triangle.determinant first last source + width * (-projection first last direction) := by ring1
    _ < Triangle.determinant first last source + target :=
      Arithmetic.add_lt_add_left_direct increaseSmall _
    _ = 0 := by dsimp only [target]; ring1

end Purelib.Geometry.Rational.Polygon.Collar
