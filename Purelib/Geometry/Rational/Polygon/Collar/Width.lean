module

public import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Quantitative widths of the original rational offsets

Incident projection floors and direction quadrances give an explicit
lower bound on the existing edge request. Squared displacement is paid
directly, retaining the requested width rather than a linear surrogate.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Collar

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Direction quadrance bounds control the absolute original direction determinant. -/
theorem direction_determinant_abs_le (first last : Canonical) {bound : Fraction.Rational}
    (firstBound : Gaussian.Norm.Basic.normSq first ≤ bound)
    (lastBound : Gaussian.Norm.Basic.normSq last ≤ bound) :
    Fraction.abs (first.re * last.im - first.im * last.re) ≤ bound := by
  have nonnegative := (Gaussian.Norm.Basic.normSq_nonneg first).trans firstBound
  have determinant := Bounds.Square.cross_sq_le_product_sums first.re first.im last.re last.im
  have identity : (first.re ^ 2 + first.im ^ 2) * (last.re ^ 2 + last.im ^ 2) =
      Gaussian.Norm.Basic.normSq first * Gaussian.Norm.Basic.normSq last := by
    unfold Gaussian.Norm.Basic.normSq
    ring1
  have product : Gaussian.Norm.Basic.normSq first * Gaussian.Norm.Basic.normSq last ≤ bound ^ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct firstBound (Gaussian.Norm.Basic.normSq_nonneg last)).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound nonnegative).trans_eq (by ring1))
  apply Arithmetic.le_of_sq_le_sq_direct nonnegative
  rewrite [Bounds.Abs.abs_sq_direct]
  exact determinant.trans (identity.trans_le product)

/-- A common incident projection floor bounds the existing edge request from below.

The same direction quadrance bound controls its absolute determinant.
The request denominator is consequently at most twice that bound plus
two, uniformly in both incident directions.
-/
theorem edgeRequest_lower (source target firstDirection lastDirection : Canonical)
    {leading bound : Fraction.Rational} (leadingNonnegative : 0 ≤ leading)
    (firstProjection : leading ≤ projection source target firstDirection)
    (lastProjection : leading ≤ projection source target lastDirection)
    (firstBound : Gaussian.Norm.Basic.normSq firstDirection ≤ bound)
    (lastBound : Gaussian.Norm.Basic.normSq lastDirection ≤ bound) :
    leading / (2 * (bound + 1)) ≤ edgeRequest source target firstDirection lastDirection := by
  let determinant := firstDirection.re * lastDirection.im - firstDirection.im * lastDirection.re
  have absolute := direction_determinant_abs_le firstDirection lastDirection firstBound lastBound
  have denominatorPositive : 0 < 2 * (Fraction.abs determinant + 1) :=
    Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.abs_nonneg_direct determinant) (by decide))
  have denominatorBound : 2 * (Fraction.abs determinant + 1) ≤ 2 * (bound + 1) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_right_direct absolute 1) (by decide)
  rewrite [edgeRequest_read]
  exact (Field.div_le_div_of_nonneg_left_direct leadingNonnegative denominatorPositive denominatorBound).trans
    (Field.divide_mono (Basic.le_min firstProjection lastProjection) denominatorPositive)

/-- A width proportional to the step pays the original request for bounded balanced directions.

Both incident projections are at least one quarter of the displayed
length floor times the step, and both direction quadrances are at most
four. The proportional width coefficient is at most one fortieth of
that length floor.
-/
theorem scaled_width_paid (source target firstDirection lastDirection : Canonical)
    {length step ratio : Fraction.Rational} (lengthNonnegative : 0 ≤ length) (stepNonnegative : 0 ≤ step)
    (firstProjection : length * step / 4 ≤ projection source target firstDirection)
    (lastProjection : length * step / 4 ≤ projection source target lastDirection)
    (firstBound : Gaussian.Norm.Basic.normSq firstDirection ≤ 4)
    (lastBound : Gaussian.Norm.Basic.normSq lastDirection ≤ 4) (ratioBound : ratio ≤ length / 40) :
    ratio * step ≤ edgeRequest source target firstDirection lastDirection := by
  have lower := edgeRequest_lower source target firstDirection lastDirection
    (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct lengthNonnegative stepNonnegative) (by decide))
    firstProjection lastProjection firstBound lastBound
  have factor : (length / 40) * step = (length * step / 4) / (2 * ((4 : Fraction.Rational) + 1)) := by
    have reciprocal : (40 : Fraction.Rational)⁻¹ =
        (4 : Fraction.Rational)⁻¹ * (2 * ((4 : Fraction.Rational) + 1))⁻¹ := by
      change ((40 : Nat) : Fraction.Rational)⁻¹ = _
      rewrite [Fraction.Cast.natCast_eq_fromInt]
      decide
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, reciprocal]
    ring1
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct ratioBound stepNonnegative).trans
    (factor.trans_le lower)

/-- Pay the actual squared offset displacement using the supplied direction bound.

The width itself is retained. Its square and the same original direction
quadrance directly pay the requested error; no sufficient linear width
request is evaluated.
-/
theorem point_close_of_normSq_le (source direction : Canonical) {width bound target : Fraction.Rational}
    (directionBound : Gaussian.Norm.Basic.normSq direction ≤ bound) (paid : width ^ 2 * bound < target) :
    Gaussian.Norm.Basic.normSq (point source direction width - source) < target := by
  rewrite [point_normSq_sub]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct directionBound (Arithmetic.sq_nonneg_direct width)).trans_lt paid

end Purelib.Geometry.Rational.Polygon.Collar
