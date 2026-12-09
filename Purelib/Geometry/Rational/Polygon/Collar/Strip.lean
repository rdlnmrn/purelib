module

public import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Geometry.Rational.Polygon.Collar.Width
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Square
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Triangle.Bounds
import Purelib.Tactic.Ring

/-!
# Signed secants of an original rational offset edge

The offset uses the original clockwise convention. Explicit bounds on a
query displacement and its secant give strict determinant margins against
the same affine segment between the original offset endpoints. No point,
direction, stage or approximation certificate is constructed here.
-/

namespace Purelib.Geometry.Rational.Polygon.Collar

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine

/-- The coordinate cross product of two retained Gaussian rational vectors. -/
private def cross (first last : Canonical) : Fraction.Rational :=
  first.re * last.im - first.im * last.re

/-- A strict square bound controls the signed rational reading at a nonnegative endpoint. -/
private theorem lt_of_sq_lt_sq {source bound : Fraction.Rational}
    (boundNonnegative : 0 ≤ bound) (squares : source ^ 2 < bound ^ 2) : source < bound := by
  have weak := Arithmetic.le_of_sq_le_sq_direct boundNonnegative squares.1
  refine ⟨weak, ?_⟩
  intro reverse
  have same := Basic.le_antisymm _ _ weak reverse
  apply squares.2
  rewrite [same]
  exact Basic.le_refl _

/-- A paid product of two quadrances bounds their scaled signed cross product from below. -/
private theorem cross_scaled_lower (first last : Canonical) {scale margin : Fraction.Rational}
    (marginNonnegative : 0 ≤ margin)
    (paid : scale ^ 2 * Norm.Basic.normSq first * Norm.Basic.normSq last < margin ^ 2) :
    -margin < scale * cross first last := by
  have bounded : cross first last ^ 2 ≤ Norm.Basic.normSq first * Norm.Basic.normSq last :=
    Bounds.Square.cross_sq_le_product_sums first.re first.im last.re last.im
  have squareBound : (-(scale * cross first last)) ^ 2 ≤
      scale ^ 2 * Norm.Basic.normSq first * Norm.Basic.normSq last := by
    calc
      (-(scale * cross first last)) ^ 2 = scale ^ 2 * cross first last ^ 2 := by ring1
      _ ≤ scale ^ 2 * (Norm.Basic.normSq first * Norm.Basic.normSq last) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (Arithmetic.sq_nonneg_direct scale)
      _ = scale ^ 2 * Norm.Basic.normSq first * Norm.Basic.normSq last := by ring1
  have negative := lt_of_sq_lt_sq marginNonnegative (squareBound.trans_lt paid)
  have reversed := Arithmetic.neg_lt_neg_direct negative
  simpa only [neg_neg] using reversed

/-- The retained length and width controls bound both small ratio squares. -/
private theorem ratio_squares {length ratio : Fraction.Rational}
    (lengthBound : length ≤ 1) (ratioNonnegative : 0 ≤ ratio) (ratioPaid : 80 * ratio ≤ length) :
    16 * ratio ^ 2 ≤ 1 ∧ 64 * ratio ^ 2 ≤ 1 := by
  have fourBound : 4 * ratio ≤ 1 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 4) (n := 80) (by decide)) ratioNonnegative).trans
      (ratioPaid.trans lengthBound)
  have eightBound : 8 * ratio ≤ 1 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 8) (n := 80) (by decide)) ratioNonnegative).trans
      (ratioPaid.trans lengthBound)
  constructor
  · calc
      16 * ratio ^ 2 = (4 * ratio) ^ 2 := by ring1
      _ ≤ (1 : Fraction.Rational) ^ 2 := Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (by decide) ratioNonnegative) fourBound 2
      _ = 1 := by ring1
  · calc
      64 * ratio ^ 2 = (8 * ratio) ^ 2 := by ring1
      _ ≤ (1 : Fraction.Rational) ^ 2 := Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (by decide) ratioNonnegative) eightBound 2
      _ = 1 := by ring1

/-- Both endpoint projection floors hold for the same original interpolated direction. -/
private theorem projection_floor (first last firstDirection lastDirection : Canonical)
    {length step time : Fraction.Rational}
    (firstProjection : length * step ≤ 4 * projection first last firstDirection)
    (lastProjection : length * step ≤ 4 * projection first last lastDirection)
    (timeUnit : 0 ≤ time ∧ time ≤ 1) :
    length * step ≤ 4 * projection first last (line firstDirection (lastDirection - firstDirection) time) := by
  have weighted := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct firstProjection (Arithmetic.sub_nonneg_direct timeUnit.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct lastProjection timeUnit.1)
  calc
    length * step = (1 - time) * (length * step) + time * (length * step) := by ring1
    _ ≤ (1 - time) * (4 * projection first last firstDirection) +
        time * (4 * projection first last lastDirection) := weighted
    _ = 4 * projection first last (line firstDirection (lastDirection - firstDirection) time) := by
      rewrite [projection_direction_line]
      ring1

/-- One physical payment bounds the two outer cross-product error squares. -/
private theorem outer_error_payments
    {length step squaredstep ratio gap movement interpolation secant : Fraction.Rational}
    (lengthBound : length ≤ 1) (stepSquared : step ^ 2 = squaredstep)
    (stepPositive : 0 < step) (ratioPositive : 0 < ratio) (gapPositive : 0 < gap)
    (ratioPaid : 80 * ratio ≤ length) (secantNonnegative : 0 ≤ secant)
    (secantBound : secant ≤ movement * interpolation)
    (paid : 64 * movement * interpolation * squaredstep < (ratio * length) ^ 2) :
    256 * (secant * gap ^ 2 * squaredstep ^ 2) * (4 * (ratio * step) ^ 2) <
        (gap * ratio * length * squaredstep) ^ 2 ∧
      64 * (movement * gap ^ 2 * squaredstep) * (interpolation * squaredstep ^ 2) <
        (gap * ratio * length * squaredstep) ^ 2 := by
  have squaredstepPositive : 0 < squaredstep :=
    (Arithmetic.exact_rational_sq_pos stepPositive.ne').trans_eq stepSquared
  have gapSquaredPositive := Arithmetic.exact_rational_sq_pos gapPositive.ne'
  have scalePositive := Arithmetic.mul_pos_direct gapSquaredPositive
    (Arithmetic.exact_rational_sq_pos squaredstepPositive.ne')
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct paid scalePositive
  have small := (ratio_squares lengthBound ratioPositive.le ratioPaid).1
  have coefficient : 1024 * ratio ^ 2 * secant ≤ 64 * movement * interpolation := by
    have inner := (Arithmetic.mul_le_mul_of_nonneg_right_direct small secantNonnegative).trans
      ((Fraction.Field.one_mul secant).trans_le secantBound)
    calc
      1024 * ratio ^ 2 * secant = 64 * (16 * ratio ^ 2 * secant) := by ring1
      _ ≤ 64 * (movement * interpolation) := Arithmetic.mul_le_mul_of_nonneg_left_direct inner
        (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
      _ = 64 * movement * interpolation := by ring1
  have tailNonnegative := Arithmetic.mul_nonneg_direct gapSquaredPositive.le
    (Arithmetic.pow_nonneg_direct squaredstepPositive.le 3)
  constructor
  · calc
      256 * (secant * gap ^ 2 * squaredstep ^ 2) * (4 * (ratio * step) ^ 2) =
          (1024 * ratio ^ 2 * secant) * (gap ^ 2 * squaredstep ^ 2 * step ^ 2) := by ring1
      _ = (1024 * ratio ^ 2 * secant) * (gap ^ 2 * squaredstep ^ 3) := by
        rewrite [stepSquared]
        ring1
      _ ≤ (64 * movement * interpolation) * (gap ^ 2 * squaredstep ^ 3) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient tailNonnegative
      _ = (64 * movement * interpolation * squaredstep) * (gap ^ 2 * squaredstep ^ 2) := by ring1
      _ < (ratio * length) ^ 2 * (gap ^ 2 * squaredstep ^ 2) := scaled
      _ = (gap * ratio * length * squaredstep) ^ 2 := by ring1
  · calc
      64 * (movement * gap ^ 2 * squaredstep) * (interpolation * squaredstep ^ 2) =
          (64 * movement * interpolation * squaredstep) * (gap ^ 2 * squaredstep ^ 2) := by ring1
      _ < (ratio * length) ^ 2 * (gap ^ 2 * squaredstep ^ 2) := scaled
      _ = (gap * ratio * length * squaredstep) ^ 2 := by ring1

/-- One physical payment bounds the inner cross-product error after the original edge quadrance estimate. -/
private theorem inner_error_payment {length squaredstep ratio movement interpolation : Fraction.Rational}
    (squaredstepPositive : 0 < squaredstep)
    (paid : 64 * movement * interpolation * squaredstep < (ratio * length) ^ 2) :
    64 * (9 * movement * squaredstep) * (interpolation * squaredstep ^ 2) <
      (3 * ratio * length * squaredstep) ^ 2 := by
  have scalePositive : 0 < 9 * squaredstep ^ 2 := Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 9) (by decide))
    (Arithmetic.exact_rational_sq_pos squaredstepPositive.ne')
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct paid scalePositive
  calc
    64 * (9 * movement * squaredstep) * (interpolation * squaredstep ^ 2) =
        (64 * movement * interpolation * squaredstep) * (9 * squaredstep ^ 2) := by ring1
    _ < (ratio * length) ^ 2 * (9 * squaredstep ^ 2) := scaled
    _ = (3 * ratio * length * squaredstep) ^ 2 := by ring1

/-- The actual affine segment between two original offsets has a paid quadrance bound. -/
public theorem inner_edge_bound (first last firstDirection lastDirection : Canonical)
    {length step squaredstep ratio movement : Fraction.Rational}
    (lengthBound : length ≤ 1) (stepSquared : step ^ 2 = squaredstep)
    (stepPositive : 0 < step) (ratioNonnegative : 0 ≤ ratio) (ratioPaid : 80 * ratio ≤ length)
    (movementLower : 4 ≤ movement)
    (edgeBound : Norm.Basic.normSq (last - first) ≤ movement * squaredstep)
    (firstBound : Norm.Basic.normSq firstDirection ≤ 4) (lastBound : Norm.Basic.normSq lastDirection ≤ 4) :
    4 * Norm.Basic.normSq (point last lastDirection (ratio * step) -
        point first firstDirection (ratio * step)) ≤ 9 * movement * squaredstep := by
  have squaredstepPositive : 0 < squaredstep :=
    (Arithmetic.exact_rational_sq_pos stepPositive.ne').trans_eq stepSquared
  have differenceBound : Norm.Basic.normSq (lastDirection - firstDirection) ≤ 16 :=
    (Norm.Bounds.normSq_sub_le_two lastDirection firstDirection).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct lastBound firstBound) (by decide)).trans_eq (by ring1))
  have edgeRead : point last lastDirection (ratio * step) - point first firstDirection (ratio * step) =
      (last - first) + point 0 (lastDirection - firstDirection) (ratio * step) := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, point_read, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
        Gaussian.Basic.sub_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1
  have offsetRead : Norm.Basic.normSq (point 0 (lastDirection - firstDirection) (ratio * step)) =
      (ratio * step) ^ 2 * Norm.Basic.normSq (lastDirection - firstDirection) := by
    simp only [-eq_self, -iff_self, point_read, Norm.Basic.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Basic.zero_re,
      Gaussian.Basic.zero_im]
    ring1
  have offsetBound : Norm.Basic.normSq (point 0 (lastDirection - firstDirection) (ratio * step)) ≤
      16 * ratio ^ 2 * squaredstep := by
    calc
      Norm.Basic.normSq (point 0 (lastDirection - firstDirection) (ratio * step)) =
          (ratio * step) ^ 2 * Norm.Basic.normSq (lastDirection - firstDirection) := offsetRead
      _ ≤ (ratio * step) ^ 2 * 16 := Arithmetic.mul_le_mul_of_nonneg_left_direct differenceBound
        (Arithmetic.sq_nonneg_direct (ratio * step))
      _ = 16 * ratio ^ 2 * step ^ 2 := by ring1
      _ = 16 * ratio ^ 2 * squaredstep := congrArg (fun value => 16 * ratio ^ 2 * value) stepSquared
  have edgeEstimate : Norm.Basic.normSq (point last lastDirection (ratio * step) -
      point first firstDirection (ratio * step)) ≤ 2 * movement * squaredstep + 32 * ratio ^ 2 * squaredstep := by
    calc
      Norm.Basic.normSq (point last lastDirection (ratio * step) -
          point first firstDirection (ratio * step)) =
          Norm.Basic.normSq ((last - first) + point 0 (lastDirection - firstDirection) (ratio * step)) :=
        congrArg Norm.Basic.normSq edgeRead
      _ ≤ 2 * (Norm.Basic.normSq (last - first) +
          Norm.Basic.normSq (point 0 (lastDirection - firstDirection) (ratio * step))) :=
        Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * (movement * squaredstep + 16 * ratio ^ 2 * squaredstep) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct edgeBound offsetBound)
          (by decide)
      _ = 2 * movement * squaredstep + 32 * ratio ^ 2 * squaredstep := by ring1
  have small := (ratio_squares lengthBound ratioNonnegative ratioPaid).2
  have coefficient : 128 * ratio ^ 2 ≤ movement := by
    calc
      128 * ratio ^ 2 = 2 * (64 * ratio ^ 2) := by ring1
      _ ≤ 2 * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct small (by decide)
      _ = 2 := by ring1
      _ ≤ 4 := Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 4) (by decide)
      _ ≤ movement := movementLower
  have correction := Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient squaredstepPositive.le
  calc
    4 * Norm.Basic.normSq (point last lastDirection (ratio * step) -
        point first firstDirection (ratio * step)) ≤
        4 * (2 * movement * squaredstep + 32 * ratio ^ 2 * squaredstep) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct edgeEstimate (by decide)
    _ = 8 * movement * squaredstep + (128 * ratio ^ 2) * squaredstep := by ring1
    _ ≤ 8 * movement * squaredstep + movement * squaredstep :=
      Arithmetic.add_le_add_direct (Basic.le_refl _) correction
    _ = 9 * movement * squaredstep := by ring1

/-- The original clockwise inner edge has a quantitative positive side at its unperturbed outer point. -/
private theorem inner_reference_margin (first last firstDirection lastDirection : Canonical)
    {length step squaredstep ratio time : Fraction.Rational}
    (stepSquared : step ^ 2 = squaredstep) (stepPositive : 0 < step) (ratioPositive : 0 < ratio)
    (ratioPaid : 80 * ratio ≤ length)
    (firstProjection : length * step ≤ 4 * projection first last firstDirection)
    (lastProjection : length * step ≤ 4 * projection first last lastDirection)
    (firstBound : Norm.Basic.normSq firstDirection ≤ 4) (lastBound : Norm.Basic.normSq lastDirection ≤ 4)
    (timeUnit : 0 ≤ time ∧ time ≤ 1) :
    ratio * length * squaredstep ≤
      5 * cross (point last lastDirection (ratio * step) - point first firstDirection (ratio * step))
        (line first (last - first) time -
          line (point first firstDirection (ratio * step))
            (point last lastDirection (ratio * step) - point first firstDirection (ratio * step)) time) := by
  let source := line first (last - first) time
  let direction := line firstDirection (lastDirection - firstDirection) time
  let inner := line (point first firstDirection (ratio * step))
    (point last lastDirection (ratio * step) - point first firstDirection (ratio * step)) time
  let innerEdge := point last lastDirection (ratio * step) - point first firstDirection (ratio * step)
  let width := ratio * step
  have offset : inner = point source direction width :=
    point_line first last firstDirection lastDirection width time
  have reading : cross innerEdge (source - inner) =
      width * projection first last direction + width ^ 2 * cross firstDirection lastDirection := by
    rewrite [offset]
    dsimp only [innerEdge, source, direction, width]
    simp only [-eq_self, -iff_self, cross, point_read, projection, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have turnAbsolute := direction_determinant_abs_le firstDirection lastDirection firstBound lastBound
  have negativeTurn : -cross firstDirection lastDirection ≤ 4 :=
    (Basic.le_max_right (cross firstDirection lastDirection) (-cross firstDirection lastDirection)).trans turnAbsolute
  have turnLower : -4 ≤ cross firstDirection lastDirection := by
    have reverse := Arithmetic.neg_le_neg_direct negativeTurn
    simpa only [neg_neg] using reverse
  have referenceLower : width * projection first last direction - 4 * width ^ 2 ≤
      cross innerEdge (source - inner) := by
    calc
      width * projection first last direction - 4 * width ^ 2 =
          width * projection first last direction + width ^ 2 * (-4) := by ring1
      _ ≤ width * projection first last direction + width ^ 2 * cross firstDirection lastDirection :=
        Arithmetic.add_le_add_direct (Basic.le_refl _)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct turnLower (Arithmetic.sq_nonneg_direct width))
      _ = cross innerEdge (source - inner) := reading.symm
  have floor := projection_floor first last firstDirection lastDirection firstProjection lastProjection timeUnit
  have floorSlack := Arithmetic.sub_nonneg_direct floor
  have ratioSlack := Arithmetic.sub_nonneg_direct ratioPaid
  have squaredstepPositive : 0 < squaredstep :=
    (Arithmetic.exact_rational_sq_pos stepPositive.ne').trans_eq stepSquared
  have firstSlack : 0 ≤ 5 * ratio * step * (4 * projection first last direction - length * step) :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) ratioPositive.le) stepPositive.le)
      floorSlack
  have lastSlack : 0 ≤ ratio * squaredstep * (length - 80 * ratio) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct ratioPositive.le squaredstepPositive.le) ratioSlack
  have slack : 0 ≤ 5 * ratio * step * (4 * projection first last direction - length * step) +
      ratio * squaredstep * (length - 80 * ratio) :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct firstSlack lastSlack)
  have slackRead : 5 * ratio * step * (4 * projection first last direction - length * step) +
      ratio * squaredstep * (length - 80 * ratio) =
        (5 * (width * projection first last direction - 4 * width ^ 2) -
          ratio * length * squaredstep) * 4 := by
    dsimp only [width]
    rewrite [← stepSquared]
    ring1
  have positiveDifference : 0 ≤
      5 * (width * projection first last direction - 4 * width ^ 2) - ratio * length * squaredstep := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Fraction.Rational)) _ (by decide)
    calc
      0 * 4 = 0 := by ring1
      _ ≤ (5 * (width * projection first last direction - 4 * width ^ 2) -
          ratio * length * squaredstep) * 4 := slack.trans_eq slackRead
  exact (Arithmetic.le_of_sub_nonneg_direct positiveDifference).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct referenceLower (by decide))

section

variable (first last firstDirection lastDirection source target : Canonical)

/-- A supplied secant-aligned query pays the same generic outer margin at either original endpoint. -/
private theorem outer_secant_margin_of_reference
    (reading : Canonical)
    {length step squaredstep ratio gap time movement interpolation secant : Fraction.Rational}
    (lengthPositive : 0 < length) (lengthBound : length ≤ 1)
    (stepPositive : 0 < step) (stepSquared : step ^ 2 = squaredstep)
    (ratioPositive : 0 < ratio) (ratioPaid : 80 * ratio ≤ length) (gapPositive : 0 < gap)
    (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (firstProjection : length * step ≤ 4 * projection first last firstDirection)
    (lastProjection : length * step ≤ 4 * projection first last lastDirection)
    (firstBound : Norm.Basic.normSq firstDirection ≤ 4) (lastBound : Norm.Basic.normSq lastDirection ≤ 4)
    (movementNonnegative : 0 ≤ movement)
    (secantNonnegative : 0 ≤ secant) (secantBound : secant ≤ movement * interpolation)
    (movementBound : Norm.Basic.normSq (target - source) ≤ movement * gap ^ 2 * squaredstep)
    (interpolationBound : Norm.Basic.normSq (reading - line first (last - first) time) ≤
      interpolation * squaredstep ^ 2)
    (relativeBound : Norm.Basic.normSq (target - source - line 0 (last - first) gap) ≤
      secant * gap ^ 2 * squaredstep ^ 2)
    (aligned : cross (target - source) (reading - source) = 0)
    (paid : 64 * movement * interpolation * squaredstep < (ratio * length) ^ 2) :
    gap * ratio * length * squaredstep <
      16 * Triangle.determinant
        (line (point first firstDirection (ratio * step))
          (point last lastDirection (ratio * step) - point first firstDirection (ratio * step)) time)
        target source := by
  let outer := line first (last - first) time
  let direction := line firstDirection (lastDirection - firstDirection) time
  let inner := line (point first firstDirection (ratio * step))
    (point last lastDirection (ratio * step) - point first firstDirection (ratio * step)) time
  let width := ratio * step
  let margin := gap * ratio * length * squaredstep
  let reference := cross (line 0 (last - first) gap) (outer - inner)
  let firstError := cross (target - source - line 0 (last - first) gap) (outer - inner)
  let lastError := cross (target - source) (reading - outer)
  have squaredstepPositive : 0 < squaredstep :=
    (Arithmetic.exact_rational_sq_pos stepPositive.ne').trans_eq stepSquared
  have marginPositive : 0 < margin := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct gapPositive ratioPositive) lengthPositive)
    squaredstepPositive
  have offset : inner = point outer direction width :=
    point_line first last firstDirection lastDirection width time
  have directionBound : Norm.Basic.normSq direction ≤ 4 :=
    Segment.normSq_line_le_of_endpoint_bounds firstDirection lastDirection firstBound lastBound timeUnit
  have offsetRead : Norm.Basic.normSq (outer - inner) = width ^ 2 * Norm.Basic.normSq direction := by
    rewrite [offset]
    simp only [-eq_self, -iff_self, point_read, Norm.Basic.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have offsetBound : Norm.Basic.normSq (outer - inner) ≤ 4 * width ^ 2 :=
    offsetRead.trans_le ((Arithmetic.mul_le_mul_of_nonneg_left_direct directionBound
      (Arithmetic.sq_nonneg_direct width)).trans_eq (by ring1))
  have floor := projection_floor first last firstDirection lastDirection firstProjection lastProjection timeUnit
  have referenceRead : reference = width * gap * projection first last direction := by
    dsimp only [reference]
    rewrite [offset]
    simp only [-eq_self, -iff_self, cross, point_read, projection, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have referenceFloor : margin ≤ 4 * reference := by
    calc
      margin = width * gap * (length * step) := by
        dsimp only [margin, width]
        rewrite [← stepSquared]
        ring1
      _ ≤ width * gap * (4 * projection first last direction) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct floor
          (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct ratioPositive.le stepPositive.le) gapPositive.le)
      _ = 4 * reference := by rewrite [referenceRead]; ring1
  have errorPayments := outer_error_payments lengthBound stepSquared stepPositive ratioPositive gapPositive
    ratioPaid secantNonnegative secantBound paid
  have firstProduct : 256 * Norm.Basic.normSq (target - source - line 0 (last - first) gap) *
      Norm.Basic.normSq (outer - inner) < margin ^ 2 := by
    calc
      256 * Norm.Basic.normSq (target - source - line 0 (last - first) gap) *
          Norm.Basic.normSq (outer - inner) ≤
          256 * (secant * gap ^ 2 * squaredstep ^ 2) * (4 * width ^ 2) := by
        apply Arithmetic.mul_le_mul_direct
        · exact Arithmetic.mul_le_mul_of_nonneg_left_direct relativeBound
            (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)).le
        · exact offsetBound
        · exact Norm.Basic.normSq_nonneg _
        · exact Arithmetic.mul_nonneg_direct
            (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)).le
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct secantNonnegative (Arithmetic.sq_nonneg_direct gap))
              (Arithmetic.sq_nonneg_direct squaredstep))
      _ < margin ^ 2 := errorPayments.1
  have lastProduct : 64 * Norm.Basic.normSq (target - source) * Norm.Basic.normSq (reading - outer) < margin ^ 2 := by
    calc
      64 * Norm.Basic.normSq (target - source) * Norm.Basic.normSq (reading - outer) ≤
          64 * (movement * gap ^ 2 * squaredstep) * (interpolation * squaredstep ^ 2) := by
        apply Arithmetic.mul_le_mul_direct
        · exact Arithmetic.mul_le_mul_of_nonneg_left_direct movementBound
            (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
        · exact interpolationBound
        · exact Norm.Basic.normSq_nonneg _
        · exact Arithmetic.mul_nonneg_direct
            (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct movementNonnegative (Arithmetic.sq_nonneg_direct gap))
              squaredstepPositive.le)
      _ < margin ^ 2 := errorPayments.2
  have firstLower : -margin < 16 * firstError := by
    apply cross_scaled_lower _ _ marginPositive.le
    calc
      (16 : Fraction.Rational) ^ 2 * Norm.Basic.normSq (target - source - line 0 (last - first) gap) *
          Norm.Basic.normSq (outer - inner) =
          256 * Norm.Basic.normSq (target - source - line 0 (last - first) gap) *
            Norm.Basic.normSq (outer - inner) := by ring1
      _ < margin ^ 2 := firstProduct
  have lastLower : -margin < 8 * lastError := by
    apply cross_scaled_lower _ _ marginPositive.le
    calc
      (8 : Fraction.Rational) ^ 2 * Norm.Basic.normSq (target - source) * Norm.Basic.normSq (reading - outer) =
          64 * Norm.Basic.normSq (target - source) * Norm.Basic.normSq (reading - outer) := by ring1
      _ < margin ^ 2 := lastProduct
  have doubledLast : -(2 * margin) < 16 * lastError := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide) lastLower
    exact (show -(2 * margin) = 2 * (-margin) by ring1).trans_lt (scaled.trans_eq (by ring1))
  have errors : -(3 * margin) < 16 * firstError + 16 * lastError :=
    (show -(3 * margin) = -margin + -(2 * margin) by ring1).trans_lt
      (Arithmetic.add_lt_add_direct firstLower doubledLast)
  have leading : 4 * margin ≤ 16 * reference :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct referenceFloor (show (0 : Fraction.Rational) ≤ 4 by decide)).trans_eq
      (by ring1)
  have identity : Triangle.determinant inner target source = reference + firstError + lastError := by
    have expansion : Triangle.determinant inner target source + cross (target - source) (reading - source) =
        reference + firstError + lastError := by
      dsimp only [reference, firstError, lastError]
      simp only [-eq_self, -iff_self, Triangle.determinant, cross, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
      ring1
    rewrite [aligned] at expansion
    exact (show Triangle.determinant inner target source = Triangle.determinant inner target source + 0 by ring1).trans
      expansion
  calc
    margin = 4 * margin + -(3 * margin) := by ring1
    _ ≤ 16 * reference + -(3 * margin) := Arithmetic.add_le_add_right_direct leading _
    _ < 16 * reference + (16 * firstError + 16 * lastError) :=
      Arithmetic.add_lt_add_left_direct errors _
    _ = 16 * Triangle.determinant inner target source := by rewrite [identity]; ring1

/-- A paid outer secant has a strict positive determinant against the same original clockwise inner segment.

The movement, interpolation and relative secant constants are supplied
independently. Their sole compatibility condition is `secant ≤ movement *
interpolation`; the physical payment is independent of the positive gap.
The scaled conclusion is the exact margin `gap * ratio * length * squaredstep / 16`.
-/
public theorem outer_secant_margin
    {length step squaredstep ratio gap time movement interpolation secant : Fraction.Rational}
    (lengthPositive : 0 < length) (lengthBound : length ≤ 1)
    (stepPositive : 0 < step) (stepSquared : step ^ 2 = squaredstep)
    (ratioPositive : 0 < ratio) (ratioPaid : 80 * ratio ≤ length) (gapPositive : 0 < gap)
    (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (firstProjection : length * step ≤ 4 * projection first last firstDirection)
    (lastProjection : length * step ≤ 4 * projection first last lastDirection)
    (firstBound : Norm.Basic.normSq firstDirection ≤ 4) (lastBound : Norm.Basic.normSq lastDirection ≤ 4)
    (movementNonnegative : 0 ≤ movement)
    (secantNonnegative : 0 ≤ secant) (secantBound : secant ≤ movement * interpolation)
    (movementBound : Norm.Basic.normSq (target - source) ≤ movement * gap ^ 2 * squaredstep)
    (interpolationBound : Norm.Basic.normSq (source - line first (last - first) time) ≤
      interpolation * squaredstep ^ 2)
    (relativeBound : Norm.Basic.normSq (target - source - line 0 (last - first) gap) ≤
      secant * gap ^ 2 * squaredstep ^ 2)
    (paid : 64 * movement * interpolation * squaredstep < (ratio * length) ^ 2) :
    gap * ratio * length * squaredstep <
      16 * Triangle.determinant
        (line (point first firstDirection (ratio * step))
          (point last lastDirection (ratio * step) - point first firstDirection (ratio * step)) time)
        target source := by
  apply outer_secant_margin_of_reference first last firstDirection lastDirection source target source
    lengthPositive lengthBound stepPositive stepSquared ratioPositive ratioPaid gapPositive timeUnit
    firstProjection lastProjection firstBound lastBound movementNonnegative secantNonnegative secantBound
    movementBound interpolationBound relativeBound
  · simp only [-eq_self, -iff_self, cross, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  · exact paid

/-- The same paid outer secant has its signed margin at the actual later endpoint's original inner point.

Only the interpolation reading changes to the target. The secant and its
relative-error bound retain the same orientation and positive parameter
gap. Its cross product with the difference of its two endpoints is zero,
so the same scalar payment supplies this later-anchor margin.
-/
public theorem outer_secant_margin_at_target
    {length step squaredstep ratio gap time movement interpolation secant : Fraction.Rational}
    (lengthPositive : 0 < length) (lengthBound : length ≤ 1)
    (stepPositive : 0 < step) (stepSquared : step ^ 2 = squaredstep)
    (ratioPositive : 0 < ratio) (ratioPaid : 80 * ratio ≤ length) (gapPositive : 0 < gap)
    (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (firstProjection : length * step ≤ 4 * projection first last firstDirection)
    (lastProjection : length * step ≤ 4 * projection first last lastDirection)
    (firstBound : Norm.Basic.normSq firstDirection ≤ 4) (lastBound : Norm.Basic.normSq lastDirection ≤ 4)
    (movementNonnegative : 0 ≤ movement)
    (secantNonnegative : 0 ≤ secant) (secantBound : secant ≤ movement * interpolation)
    (movementBound : Norm.Basic.normSq (target - source) ≤ movement * gap ^ 2 * squaredstep)
    (interpolationBound : Norm.Basic.normSq (target - line first (last - first) time) ≤
      interpolation * squaredstep ^ 2)
    (relativeBound : Norm.Basic.normSq (target - source - line 0 (last - first) gap) ≤
      secant * gap ^ 2 * squaredstep ^ 2)
    (paid : 64 * movement * interpolation * squaredstep < (ratio * length) ^ 2) :
    gap * ratio * length * squaredstep <
      16 * Triangle.determinant
        (line (point first firstDirection (ratio * step))
          (point last lastDirection (ratio * step) - point first firstDirection (ratio * step)) time)
        target source := by
  apply outer_secant_margin_of_reference first last firstDirection lastDirection source target target
    lengthPositive lengthBound stepPositive stepSquared ratioPositive ratioPaid gapPositive timeUnit
    firstProjection lastProjection firstBound lastBound movementNonnegative secantNonnegative secantBound
    movementBound interpolationBound relativeBound
  · simp only [-eq_self, -iff_self, cross, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  · exact paid

end

/-- The actual original inner edge has a strict positive determinant at a nearby outer query.

The original edge quadrance is controlled by `movement`, which is at least
four. The same physical payment used for outer secants leaves the exact
scaled margin `ratio * length * squaredstep / 80` after the original
clockwise offset and the supplied interpolation displacement.
-/
public theorem inner_edge_margin (first last firstDirection lastDirection query : Canonical)
    {length step squaredstep ratio time movement interpolation : Fraction.Rational}
    (lengthPositive : 0 < length) (lengthBound : length ≤ 1)
    (stepPositive : 0 < step) (stepSquared : step ^ 2 = squaredstep)
    (ratioPositive : 0 < ratio) (ratioPaid : 80 * ratio ≤ length)
    (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (firstProjection : length * step ≤ 4 * projection first last firstDirection)
    (lastProjection : length * step ≤ 4 * projection first last lastDirection)
    (firstBound : Norm.Basic.normSq firstDirection ≤ 4) (lastBound : Norm.Basic.normSq lastDirection ≤ 4)
    (movementLower : 4 ≤ movement) (interpolationNonnegative : 0 ≤ interpolation)
    (edgeBound : Norm.Basic.normSq (last - first) ≤ movement * squaredstep)
    (interpolationBound : Norm.Basic.normSq (query - line first (last - first) time) ≤
      interpolation * squaredstep ^ 2)
    (paid : 64 * movement * interpolation * squaredstep < (ratio * length) ^ 2) :
    ratio * length * squaredstep <
      80 * Triangle.determinant (point first firstDirection (ratio * step))
        (point last lastDirection (ratio * step)) query := by
  let outer := line first (last - first) time
  let inner := line (point first firstDirection (ratio * step))
    (point last lastDirection (ratio * step) - point first firstDirection (ratio * step)) time
  let innerEdge := point last lastDirection (ratio * step) - point first firstDirection (ratio * step)
  let margin := ratio * length * squaredstep
  let reference := cross innerEdge (outer - inner)
  let error := cross innerEdge (query - outer)
  have squaredstepPositive : 0 < squaredstep :=
    (Arithmetic.exact_rational_sq_pos stepPositive.ne').trans_eq stepSquared
  have marginPositive : 0 < margin := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct ratioPositive lengthPositive) squaredstepPositive
  have bound := inner_edge_bound first last firstDirection lastDirection lengthBound stepSquared stepPositive
    ratioPositive.le ratioPaid movementLower edgeBound firstBound lastBound
  have referenceFloor : margin ≤ 5 * reference :=
    inner_reference_margin first last firstDirection lastDirection stepSquared stepPositive ratioPositive ratioPaid
      firstProjection lastProjection firstBound lastBound timeUnit
  have errorPayment := inner_error_payment squaredstepPositive paid
  have errorProduct : 256 * Norm.Basic.normSq innerEdge * Norm.Basic.normSq (query - outer) < (3 * margin) ^ 2 := by
    calc
      256 * Norm.Basic.normSq innerEdge * Norm.Basic.normSq (query - outer) ≤
          256 * Norm.Basic.normSq innerEdge * (interpolation * squaredstep ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct interpolationBound
          (Arithmetic.mul_nonneg_direct
            (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)).le
            (Norm.Basic.normSq_nonneg innerEdge))
      _ = 64 * (4 * Norm.Basic.normSq innerEdge) * (interpolation * squaredstep ^ 2) := by ring1
      _ ≤ 64 * (9 * movement * squaredstep) * (interpolation * squaredstep ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct bound
            (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le)
          (Arithmetic.mul_nonneg_direct interpolationNonnegative (Arithmetic.sq_nonneg_direct squaredstep))
      _ < (3 * ratio * length * squaredstep) ^ 2 := errorPayment
      _ = (3 * margin) ^ 2 := by dsimp only [margin]; ring1
  have errorLower : -(3 * margin) < 16 * error := by
    apply cross_scaled_lower _ _
      (Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 3 by decide) marginPositive.le)
    calc
      (16 : Fraction.Rational) ^ 2 * Norm.Basic.normSq innerEdge * Norm.Basic.normSq (query - outer) =
          256 * Norm.Basic.normSq innerEdge * Norm.Basic.normSq (query - outer) := by ring1
      _ < (3 * margin) ^ 2 := errorProduct
  have scaledError : -(15 * margin) < 80 * error := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct
      (show (0 : Fraction.Rational) < 5 by decide) errorLower
    exact (show -(15 * margin) = 5 * -(3 * margin) by ring1).trans_lt (scaled.trans_eq (by ring1))
  have scaledReference : 16 * margin ≤ 80 * reference :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct referenceFloor
      (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le).trans_eq (by ring1)
  have identity : Triangle.determinant (point first firstDirection (ratio * step))
      (point last lastDirection (ratio * step)) query = reference + error := by
    dsimp only [reference, error, innerEdge, inner]
    simp only [-eq_self, -iff_self, cross, Triangle.determinant, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Basic.add_re,
      Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  calc
    margin = 16 * margin + -(15 * margin) := by ring1
    _ ≤ 80 * reference + -(15 * margin) := Arithmetic.add_le_add_right_direct scaledReference _
    _ < 80 * reference + 80 * error := Arithmetic.add_lt_add_left_direct scaledError _
    _ = 80 * Triangle.determinant (point first firstDirection (ratio * step))
        (point last lastDirection (ratio * step)) query := by rewrite [identity]; ring1

/-- A positive affine parameter gap scales the original inner-edge signed margin exactly.

Both first arguments are points of the same retained affine inner segment.
The earlier margin is transported by the positive parameter difference;
no second point, direction or offset bank is constructed.
-/
public theorem inner_secant_margin (first last firstDirection lastDirection query : Canonical)
    {width time gap margin : Fraction.Rational}
    (gapPositive : 0 < gap)
    (edgeMargin : margin < 80 * Triangle.determinant (point first firstDirection width)
      (point last lastDirection width) query) :
    gap * margin < 80 * Triangle.determinant
      (line (point first firstDirection width)
        (point last lastDirection width - point first firstDirection width) time)
      (line (point first firstDirection width)
        (point last lastDirection width - point first firstDirection width) (time + gap)) query := by
  have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct gapPositive edgeMargin
  have reading : Triangle.determinant
      (line (point first firstDirection width)
        (point last lastDirection width - point first firstDirection width) time)
      (line (point first firstDirection width)
        (point last lastDirection width - point first firstDirection width) (time + gap)) query =
      gap * Triangle.determinant (point first firstDirection width) (point last lastDirection width) query := by
    simp only [-eq_self, -iff_self, Triangle.determinant, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Basic.add_re,
      Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  exact scaled.trans_eq (by rewrite [reading]; ring1)

/-- A unit convex combination of two strict positive scalar readings remains strict positive. -/
private theorem weighted_positive {first last time : Fraction.Rational}
    (firstPositive : 0 < first) (lastPositive : 0 < last) (unit : 0 ≤ time ∧ time ≤ 1) :
    0 < (1 - time) * first + time * last := by
  let floor := min first last
  have floorPositive : 0 < floor := Basic.lt_min firstPositive lastPositive
  have weighted : (1 - time) * floor + time * floor ≤ (1 - time) * first + time * last :=
    Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) (Arithmetic.sub_nonneg_direct unit.2))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) unit.1)
  exact floorPositive.trans_le ((show floor = (1 - time) * floor + time * floor by ring1).trans_le weighted)

/-- Positive inner and outer secant sides separate all points of the corresponding ruled fibres.

The first fibre is allowed any rational parameter; the second lies on its
closed unit segment. Both signed side readings retain the same original
outer source, so their convex combination cannot vanish at a meeting.
-/
public theorem ruled_fibres_ne (innerSource innerTarget outerSource outerTarget : Canonical)
    {sourceTime targetTime : Fraction.Rational}
    (innerPositive : 0 < Triangle.determinant innerSource innerTarget outerSource)
    (outerPositive : 0 < Triangle.determinant innerSource outerTarget outerSource)
    (targetUnit : 0 ≤ targetTime ∧ targetTime ≤ 1) :
    line innerSource (outerSource - innerSource) sourceTime ≠
      line innerTarget (outerTarget - innerTarget) targetTime := by
  have weighted := weighted_positive innerPositive outerPositive targetUnit
  have weightedReading : (1 - targetTime) * Triangle.determinant innerSource innerTarget outerSource +
      targetTime * Triangle.determinant innerSource outerTarget outerSource =
        Triangle.determinant innerSource (line innerTarget (outerTarget - innerTarget) targetTime) outerSource := by
    simp only [-eq_self, -iff_self, Triangle.determinant, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have sidePositive := weighted.trans_eq weightedReading
  intro meeting
  have sourceReading :
      Triangle.determinant innerSource (line innerSource (outerSource - innerSource) sourceTime) outerSource = 0 := by
    simp only [-eq_self, -iff_self, Triangle.determinant, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have zero := (congrArg (fun query => Triangle.determinant innerSource query outerSource) meeting).symm.trans
    sourceReading
  exact sidePositive.ne' zero

/-- Common signed margins give a uniform positive quadrance floor between two original ruled fibres.

The supplied bound controls the same source fibre vector. Both signed
readings use one positive scale, and the original cross-product square
bound converts their convex margin to a distance floor without a square
root. The first fibre parameter need not belong to the unit interval.
-/
public theorem ruled_fibres_distance_lower (innerSource innerTarget outerSource outerTarget : Canonical)
    {sourceTime targetTime margin scale bound : Fraction.Rational}
    (marginNonnegative : 0 ≤ margin) (scalePositive : 0 < scale) (boundPositive : 0 < bound)
    (innerMargin : margin ≤ scale * Triangle.determinant innerSource innerTarget outerSource)
    (outerMargin : margin ≤ scale * Triangle.determinant innerSource outerTarget outerSource)
    (sourceBound : Norm.Basic.normSq (outerSource - innerSource) ≤ bound)
    (targetUnit : 0 ≤ targetTime ∧ targetTime ≤ 1) :
    margin ^ 2 / (scale ^ 2 * bound) ≤ Norm.Basic.normSq
      (line innerTarget (outerTarget - innerTarget) targetTime -
        line innerSource (outerSource - innerSource) sourceTime) := by
  let first := line innerSource (outerSource - innerSource) sourceTime
  let last := line innerTarget (outerTarget - innerTarget) targetTime
  let displacement := last - first
  let normal := outerSource - innerSource
  have weighted := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct innerMargin (Arithmetic.sub_nonneg_direct targetUnit.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct outerMargin targetUnit.1)
  have reading :
      (1 - targetTime) * (scale * Triangle.determinant innerSource innerTarget outerSource) +
        targetTime * (scale * Triangle.determinant innerSource outerTarget outerSource) =
        scale * cross displacement normal := by
    dsimp only [displacement, first, last, normal]
    simp only [-eq_self, -iff_self, Triangle.determinant, cross, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have lower : margin ≤ scale * cross displacement normal :=
    (show margin = (1 - targetTime) * margin + targetTime * margin by ring1).trans_le
      (weighted.trans_eq reading)
  have squares := Arithmetic.pow_le_pow_direct marginNonnegative lower 2
  have crossSquare : cross displacement normal ^ 2 ≤ Norm.Basic.normSq displacement * Norm.Basic.normSq normal :=
    Bounds.Square.cross_sq_le_product_sums displacement.re displacement.im normal.re normal.im
  have scaledSquare : (scale * cross displacement normal) ^ 2 ≤
      Norm.Basic.normSq displacement * (scale ^ 2 * bound) := by
    calc
      (scale * cross displacement normal) ^ 2 = scale ^ 2 * cross displacement normal ^ 2 := by ring1
      _ ≤ scale ^ 2 * (Norm.Basic.normSq displacement * Norm.Basic.normSq normal) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct crossSquare (Arithmetic.sq_nonneg_direct scale)
      _ = (scale ^ 2 * Norm.Basic.normSq displacement) * Norm.Basic.normSq normal := by ring1
      _ ≤ (scale ^ 2 * Norm.Basic.normSq displacement) * bound :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct sourceBound
          (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct scale) (Norm.Basic.normSq_nonneg displacement))
      _ = Norm.Basic.normSq displacement * (scale ^ 2 * bound) := by ring1
  have denominatorPositive := Arithmetic.mul_pos_direct
    (Arithmetic.exact_rational_sq_pos scalePositive.ne') boundPositive
  exact (Field.div_le_iff_pos denominatorPositive).mpr (squares.trans scaledSquare)

/-- Two neighboring ruled fibres have opposite strict sides of one shared original endpoint fibre.

The shared inner and outer endpoints are literal supplied points. The
incoming readings retain the later outer anchor; the outgoing readings
retain the earlier anchor. No equality between samples of distinct
programs is obtained from this rational pointwise statement.
-/
public theorem endpoint_fibre_sides
    (incomingInner inner outgoingInner incomingOuter outer outgoingOuter : Canonical)
    {incomingTime outgoingTime : Fraction.Rational}
    (incomingInnerPositive : 0 < Triangle.determinant incomingInner inner outer)
    (incomingOuterPositive : 0 < Triangle.determinant inner outer incomingOuter)
    (outgoingInnerPositive : 0 < Triangle.determinant inner outgoingInner outer)
    (outgoingOuterPositive : 0 < Triangle.determinant inner outgoingOuter outer)
    (incomingUnit : 0 ≤ incomingTime ∧ incomingTime ≤ 1)
    (outgoingUnit : 0 ≤ outgoingTime ∧ outgoingTime ≤ 1) :
    0 < Triangle.determinant inner outer
      (line incomingInner (incomingOuter - incomingInner) incomingTime) ∧
      0 < Triangle.determinant inner
        (line outgoingInner (outgoingOuter - outgoingInner) outgoingTime) outer := by
  have incomingFirst : 0 < Triangle.determinant inner outer incomingInner :=
    incomingInnerPositive.trans_eq (Triangle.determinant_rotate inner outer incomingInner)
  have incomingPositive := weighted_positive incomingFirst incomingOuterPositive incomingUnit
  have outgoingPositive := weighted_positive outgoingInnerPositive outgoingOuterPositive outgoingUnit
  have incomingReading :
      (1 - incomingTime) * Triangle.determinant inner outer incomingInner +
        incomingTime * Triangle.determinant inner outer incomingOuter =
        Triangle.determinant inner outer
          (line incomingInner (incomingOuter - incomingInner) incomingTime) := by
    rewrite [Triangle.determinant_line]
    ring1
  have outgoingReading :
      (1 - outgoingTime) * Triangle.determinant inner outgoingInner outer +
        outgoingTime * Triangle.determinant inner outgoingOuter outer =
        Triangle.determinant inner
          (line outgoingInner (outgoingOuter - outgoingInner) outgoingTime) outer := by
    simp only [-eq_self, -iff_self, Triangle.determinant, line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  exact ⟨incomingPositive.trans_eq incomingReading, outgoingPositive.trans_eq outgoingReading⟩

/-- Strict opposite endpoint-fibre sides exclude a common point of two supplied neighboring ruled fibres.

The six endpoints are actual rational values. Application at a packet
join must first supply a common actual outer endpoint or retain and pay
an operational comparison of the original endpoint programs separately.
-/
public theorem neighboring_fibres_ne
    (incomingInner inner outgoingInner incomingOuter outer outgoingOuter : Canonical)
    {incomingTime outgoingTime : Fraction.Rational}
    (incomingInnerPositive : 0 < Triangle.determinant incomingInner inner outer)
    (incomingOuterPositive : 0 < Triangle.determinant inner outer incomingOuter)
    (outgoingInnerPositive : 0 < Triangle.determinant inner outgoingInner outer)
    (outgoingOuterPositive : 0 < Triangle.determinant inner outgoingOuter outer)
    (incomingUnit : 0 ≤ incomingTime ∧ incomingTime ≤ 1)
    (outgoingUnit : 0 ≤ outgoingTime ∧ outgoingTime ≤ 1) :
    line incomingInner (incomingOuter - incomingInner) incomingTime ≠
      line outgoingInner (outgoingOuter - outgoingInner) outgoingTime := by
  have sides := endpoint_fibre_sides incomingInner inner outgoingInner incomingOuter outer outgoingOuter
    incomingInnerPositive incomingOuterPositive outgoingInnerPositive outgoingOuterPositive incomingUnit outgoingUnit
  intro meeting
  have incomingPositive := sides.1.trans_eq
    (congrArg (fun query => Triangle.determinant inner outer query) meeting)
  have sumPositive := Arithmetic.add_pos_of_nonneg_of_pos_direct incomingPositive.le sides.2
  have sumZero : Triangle.determinant inner outer
      (line outgoingInner (outgoingOuter - outgoingInner) outgoingTime) +
        Triangle.determinant inner
          (line outgoingInner (outgoingOuter - outgoingInner) outgoingTime) outer = 0 := by
    simp only [-eq_self, -iff_self, Triangle.determinant]
    ring1
  exact sumPositive.ne' sumZero

/-- Weak opposite margins against one original endpoint fibre give a uniform distance floor between two ruled fibres.

The two margins may differ, and either may be zero. A positive sum gives
separation even when one supplied fibre is the common endpoint fibre.
The bound concerns that exact common inner-to-outer vector. All six
points and both unit fibre parameters remain the supplied values.
-/
public theorem neighboring_fibres_distance_lower
    (incomingInner inner outgoingInner incomingOuter outer outgoingOuter : Canonical)
    {incomingTime outgoingTime incomingMargin outgoingMargin bound : Fraction.Rational}
    (marginNonnegative : 0 ≤ incomingMargin + outgoingMargin) (boundPositive : 0 < bound)
    (incomingInnerMargin : incomingMargin ≤ Triangle.determinant incomingInner inner outer)
    (incomingOuterMargin : incomingMargin ≤ Triangle.determinant inner outer incomingOuter)
    (outgoingInnerMargin : outgoingMargin ≤ Triangle.determinant inner outgoingInner outer)
    (outgoingOuterMargin : outgoingMargin ≤ Triangle.determinant inner outgoingOuter outer)
    (normalBound : Norm.Basic.normSq (outer - inner) ≤ bound)
    (incomingUnit : 0 ≤ incomingTime ∧ incomingTime ≤ 1)
    (outgoingUnit : 0 ≤ outgoingTime ∧ outgoingTime ≤ 1) :
    (incomingMargin + outgoingMargin) ^ 2 / bound ≤ Norm.Basic.normSq
      (line outgoingInner (outgoingOuter - outgoingInner) outgoingTime -
        line incomingInner (incomingOuter - incomingInner) incomingTime) := by
  let incoming := line incomingInner (incomingOuter - incomingInner) incomingTime
  let outgoing := line outgoingInner (outgoingOuter - outgoingInner) outgoingTime
  have incomingFirst : incomingMargin ≤ Triangle.determinant inner outer incomingInner :=
    incomingInnerMargin.trans_eq (Triangle.determinant_rotate inner outer incomingInner)
  have incomingWeighted := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct incomingFirst (Arithmetic.sub_nonneg_direct incomingUnit.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct incomingOuterMargin incomingUnit.1)
  have incomingSide : incomingMargin ≤ Triangle.determinant inner outer incoming := by
    calc
      incomingMargin = (1 - incomingTime) * incomingMargin + incomingTime * incomingMargin := by ring1
      _ ≤ (1 - incomingTime) * Triangle.determinant inner outer incomingInner +
          incomingTime * Triangle.determinant inner outer incomingOuter := incomingWeighted
      _ = Triangle.determinant inner outer incoming := by
        dsimp only [incoming]
        rewrite [Triangle.determinant_line]
        ring1
  have outgoingFirst : outgoingMargin ≤ Triangle.determinant outer inner outgoingInner :=
    outgoingInnerMargin.trans_eq (Triangle.determinant_rotate inner outgoingInner outer).symm
  have outgoingLast : outgoingMargin ≤ Triangle.determinant outer inner outgoingOuter :=
    outgoingOuterMargin.trans_eq (Triangle.determinant_rotate inner outgoingOuter outer).symm
  have outgoingWeighted := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct outgoingFirst (Arithmetic.sub_nonneg_direct outgoingUnit.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct outgoingLast outgoingUnit.1)
  have outgoingSide : outgoingMargin ≤ Triangle.determinant outer inner outgoing := by
    calc
      outgoingMargin = (1 - outgoingTime) * outgoingMargin + outgoingTime * outgoingMargin := by ring1
      _ ≤ (1 - outgoingTime) * Triangle.determinant outer inner outgoingInner +
          outgoingTime * Triangle.determinant outer inner outgoingOuter := outgoingWeighted
      _ = Triangle.determinant outer inner outgoing := by
        dsimp only [outgoing]
        rewrite [Triangle.determinant_line]
        ring1
  have signedDifference : Triangle.determinant inner outer incoming + Triangle.determinant outer inner outgoing =
      Triangle.determinant inner outer incoming - Triangle.determinant inner outer outgoing := by
    simp only [-eq_self, -iff_self, Triangle.determinant]
    ring1
  have lower : incomingMargin + outgoingMargin ≤
      Triangle.determinant inner outer incoming - Triangle.determinant inner outer outgoing :=
    (Arithmetic.add_le_add_direct incomingSide outgoingSide).trans_eq signedDifference
  have squared := Arithmetic.pow_le_pow_direct marginNonnegative lower 2
  have distanceBound :
      (Triangle.determinant inner outer incoming - Triangle.determinant inner outer outgoing) ^ 2 ≤
        Norm.Basic.normSq (outgoing - incoming) * bound :=
    (Triangle.determinant_difference_sq_le inner outer incoming outgoing).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct normalBound
        (Norm.Basic.normSq_nonneg (incoming - outgoing))).trans_eq (by
          rewrite [Norm.Bounds.normSq_sub_symm incoming outgoing]
          ring1))
  exact (Field.div_le_iff_pos boundPositive).mpr (squared.trans distanceBound)

end Purelib.Geometry.Rational.Polygon.Collar
