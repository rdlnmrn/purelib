module
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Power.Residual.Bounds
public import Purelib.Data.Gaussian.Field
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Stability
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

open Purelib

open Purelib.Data.Gaussian.Cast

open Purelib.Data.Rat

open Purelib.Geometry.Rational

/-!
# Rational affine segments

Endpoint, displacement and rotation laws use the segment from `start` to
`finish`, parameterized by their retained difference.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Segment

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order

/-- Reversing the endpoints and the unit parameter preserves the actual affine point. -/
theorem line_reverse (start finish : Basic.Canonical) (time : Fraction.Rational) :
    line finish (start - finish) (1 - time) = line start (finish - start) time := by
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, line, Path.ofCoordinate, Basic.add_re, Basic.add_im,
      Basic.mul_re, Basic.mul_im, Basic.sub_re, Basic.sub_im] <;>
    ring1

/-- Multiplying both original segment endpoints multiplies every affine reading by the same scalar.

The parameter and the directed endpoint difference are retained. The law
also covers stationary segments and zero scalars.
-/
theorem line_mul_right (source finish scalar : Basic.Canonical) (time : Fraction.Rational) :
    line (source * scalar) (finish * scalar - source * scalar) time =
      line source (finish - source) time * scalar := by
  change source * scalar + Path.ofCoordinate time * (finish * scalar - source * scalar) =
    (source + Path.ofCoordinate time * (finish - source)) * scalar
  ring1

/-- Scaling an actual affine segment by a nonzero reference inverse divides its quadrance by the reference quadrance. -/
theorem normSq_line_mul_inv (source finish reference : Basic.Canonical) (nonzero : reference ≠ 0)
    (time : Fraction.Rational) :
    Norm.Basic.normSq (line (source * reference⁻¹) (finish * reference⁻¹ - source * reference⁻¹) time) =
      Norm.Basic.normSq (line source (finish - source) time) / Norm.Basic.normSq reference := by
  have inverseNorm := (congrArg Norm.Basic.normSq (Data.Gaussian.Field.inv_eq reference)).trans
    (Data.Gaussian.Field.normSq_inv reference nonzero)
  exact (congrArg Norm.Basic.normSq (line_mul_right source finish reference⁻¹ time)).trans
    ((Norm.Basic.normSq_mul _ _).trans
      ((congrArg (fun value : Fraction.Rational => Norm.Basic.normSq (line source (finish - source) time) * value)
        inverseNorm).trans (Fraction.Field.div_eq_mul_inv_direct _ _).symm))

/-- A retained segment floor scales by the exact same positive reference quadrance.

The supplied floor concerns the original affine reading. Division by the
nonzero reference preserves its order and the actual scaled segment.
-/
theorem normSq_line_mul_inv_lower (source finish reference : Basic.Canonical) (nonzero : reference ≠ 0)
    (time floor : Fraction.Rational) (lower : floor ≤ Norm.Basic.normSq (line source (finish - source) time)) :
    floor / Norm.Basic.normSq reference ≤
      Norm.Basic.normSq (line (source * reference⁻¹) (finish * reference⁻¹ - source * reference⁻¹) time) :=
  (Fraction.Order.Field.divide_mono lower (Norm.Basic.normSq_pos nonzero)).trans_eq
    (normSq_line_mul_inv source finish reference nonzero time).symm

/-- An affine segment between equal real coordinates keeps that same real coordinate. -/
theorem line_re_of_eq (first last : Basic.Canonical) (same : first.re = last.re)
    (time : Fraction.Rational) : (line first (last - first) time).re = first.re := by
  simp only [-eq_self, -iff_self, line, Basic.add_re, Basic.mul_re, Basic.sub_re,
    Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  rw [← same]
  ring1

/-- An affine segment between equal imaginary coordinates keeps that same imaginary coordinate. -/
theorem line_im_of_eq (first last : Basic.Canonical) (same : first.im = last.im)
    (time : Fraction.Rational) : (line first (last - first) time).im = first.im := by
  simp only [-eq_self, -iff_self, line, Basic.add_im, Basic.mul_im, Basic.sub_re,
    Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  rw [← same]
  ring1

/-- An affine segment whose endpoints coincide is constant. -/
@[simp] theorem line_self (point : Basic.Canonical) (time
  : Fraction.Rational) :
    line point (point - point) time = point := by
  rw [sub_self]
  change point + Path.ofCoordinate time * 0 = point
  rw [mul_zero, add_zero]

/-- A segment evaluated at parameter zero is its start. -/
@[simp] theorem line_segment_zero (start finish :
  Basic.Canonical) :
    line start (finish - start) 0 = start := by
  apply Basic.ext <;>
    simp only [line, Path.ofCoordinate, Basic.add_re, Basic.add_im,
      Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im] <;>
    ring1

/-- A segment evaluated at parameter one is its finish. -/
@[simp] theorem line_segment_one (start finish :
  Basic.Canonical) :
    line start (finish - start) 1 = finish := by
  apply Basic.ext <;>
    simp only [line, Path.ofCoordinate, Basic.add_re, Basic.add_im,
      Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im] <;>
    ring1

/-- A point on the displayed parameter segment is no farther from its source than the displayed endpoint displacement.
-/
theorem normSq_source_sub_line_le
    (source target : Basic.Canonical) {time : Fraction.Rational}
    (timeInside : (0 : Fraction.Rational) ≤ time ∧ time ≤ 1) :
    Norm.Basic.normSq (source -
        line source (target - source) time) ≤
      Norm.Basic.normSq (source - target) := by
  have identity :
      source - line source (target - source) time =
        Path.ofCoordinate time * (source - target) := by
    apply Basic.ext <;>
      simp only [line, Cast.ofCoordinate_re,
        Cast.ofCoordinate_im, Basic.add_re, Basic.add_im,
          Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im] <;>
      ring1
  have timeSquareLeOne : time ^ 2 ≤ (1 : Fraction.Rational) := by
    have powered := Arithmetic.pow_le_pow_direct timeInside.1
      timeInside.2 2
    simpa only [one_pow] using powered
  rw [identity, Norm.Basic.normSq_mul]
  have scalarNorm :
      Norm.Basic.normSq (Path.ofCoordinate time) = time ^ 2 := by
    simp only [Norm.Basic.normSq, Cast.ofCoordinate_re,
      Cast.ofCoordinate_im]
    ring1
  rw [scalarNorm]
  calc
    time ^ 2 * Norm.Basic.normSq (source - target) ≤
        1 * Norm.Basic.normSq (source - target) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        timeSquareLeOne (Norm.Basic.normSq_nonneg _)
    _ = Norm.Basic.normSq (source - target) := by ring1

/-- Synchronized segments with a shared source differ by at most their endpoint displacement.

The shared source cancels and the same unit parameter scales the endpoint
difference. Its squared norm is bounded by the original endpoint gap.
-/
theorem normSq_line_sub_line_same_source_le (source first last : Basic.Canonical)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Norm.Basic.normSq (line source (first - source) time - line source (last - source) time) ≤
      Norm.Basic.normSq (first - last) := by
  have same : line source (first - source) time - line source (last - source) time =
      first - line first (last - first) time := by
    unfold line
    ring1
  exact (congrArg Norm.Basic.normSq same).trans_le (normSq_source_sub_line_le first last unit)

/-- Every unit segment point differs from its target by at most the original endpoint displacement.

Reversing the segment gives the same source-displacement bound at the
complementary unit parameter. Both squared endpoint differences agree.
-/
theorem normSq_line_sub_target_le (source target : Basic.Canonical)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Norm.Basic.normSq (line source (target - source) time - target) ≤ Norm.Basic.normSq (source - target) := by
  have reverseUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  have bound := normSq_source_sub_line_le target source reverseUnit
  rewrite [line_reverse] at bound
  exact ((Norm.Bounds.normSq_sub_symm _ _).trans_le bound).trans_eq (Norm.Bounds.normSq_sub_symm _ _)

/-- A chord close to a positively bounded source keeps one quarter of that source's quadrance floor.

The complete unit segment stays within the endpoint displacement from its
source. The squared triangle inequality then transfers the same displayed
floor to every chord point, including both endpoints.
-/
theorem normSq_line_lower_of_close (source target : Basic.Canonical) {lower time : Fraction.Rational}
    (sourceLower : lower ≤ Norm.Basic.normSq source)
    (close : Norm.Basic.normSq (source - target) ≤ lower / 4)
    (inside : 0 ≤ time ∧ time ≤ 1) : lower / 4 ≤ Norm.Basic.normSq (line source (target - source) time) := by
  let point := line source (target - source) time
  have tail := (normSq_source_sub_line_le source target inside).trans close
  have triangle := Norm.Bounds.normSq_add_le_two point (source - point)
  rewrite [show point + (source - point) = source by ring1] at triangle
  have bounded := sourceLower.trans (triangle.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) tail) (by decide)))
  have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
    (show (0 : Fraction.Rational) ≤ 2 by decide)
  have quarter : 4 * (lower / 4) = lower :=
    (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide))
  have scalar : 2 * (2 * (Norm.Basic.normSq point + lower / 4)) = 4 * Norm.Basic.normSq point + lower := by
    calc
      _ = 4 * Norm.Basic.normSq point + 4 * (lower / 4) := by ring1
      _ = _ := congrArg (fun value => 4 * Norm.Basic.normSq point + value) quarter
  have translated : lower + lower ≤ 4 * Norm.Basic.normSq point + lower :=
    (show lower + lower = 2 * lower by ring1).trans_le (doubled.trans_eq scalar)
  exact (Fraction.Order.Field.div_le_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
    ((Arithmetic.le_of_add_le_add_right_direct translated).trans_eq (Fraction.Field.mul_comm _ _))

/-- The squared norm of a unit segment is bounded by the same affine combination of endpoint squared norms.

The nonnegative correction is the endpoint displacement quadrance times
both unit weights. The identity uses the original two endpoint values and
the displayed rational parameter, without choosing a norm representation.
-/
theorem normSq_line_le_convex (source target : Basic.Canonical) {time : Fraction.Rational}
    (timeInside : 0 ≤ time ∧ time ≤ 1) :
    Norm.Basic.normSq (line source (target - source) time) ≤
      (1 - time) * Norm.Basic.normSq source + time * Norm.Basic.normSq target := by
  have nonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct timeInside.1 (Arithmetic.sub_nonneg_direct timeInside.2))
    (Norm.Basic.normSq_nonneg (target - source))
  have identity : (1 - time) * Norm.Basic.normSq source + time * Norm.Basic.normSq target -
      Norm.Basic.normSq (line source (target - source) time) =
        (time * (1 - time)) * Norm.Basic.normSq (target - source) := by
    simp only [-eq_self, -iff_self, Norm.Basic.normSq, line, Cast.ofCoordinate_re, Cast.ofCoordinate_im,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Basic.sub_re, Basic.sub_im]
    ring1
  exact Arithmetic.le_of_sub_nonneg_direct (nonnegative.trans_eq identity.symm)

/-- A common endpoint quadrance bound holds along the complete affine segment. -/
theorem normSq_line_le_of_endpoint_bounds (source target : Basic.Canonical) {bound time : Fraction.Rational}
    (sourceBound : Norm.Basic.normSq source ≤ bound) (targetBound : Norm.Basic.normSq target ≤ bound)
    (timeInside : 0 ≤ time ∧ time ≤ 1) : Norm.Basic.normSq (line source (target - source) time) ≤ bound := by
  have weighted := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceBound (Arithmetic.sub_nonneg_direct timeInside.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct targetBound timeInside.1)
  exact (normSq_line_le_convex source target timeInside).trans (weighted.trans_eq (by ring1))

/-- Synchronized unit segments preserve a common squared-distance bound on their paired endpoints.

The difference is the affine interpolation of the two original endpoint
errors. Its convex quadrance bound uses the same displayed unit parameter.
-/
theorem normSq_line_sub_line_le_of_endpoint_bounds (first second third fourth : Basic.Canonical)
    {bound time : Fraction.Rational}
    (sourceBound : Norm.Basic.normSq (first - third) ≤ bound)
    (targetBound : Norm.Basic.normSq (second - fourth) ≤ bound)
    (unit : 0 ≤ time ∧ time ≤ 1) :
    Norm.Basic.normSq (line first (second - first) time - line third (fourth - third) time) ≤ bound := by
  have same : line first (second - first) time - line third (fourth - third) time =
      line (first - third) ((second - fourth) - (first - third)) time := by
    unfold line
    ring1
  exact (congrArg Norm.Basic.normSq same).trans_le
    (normSq_line_le_of_endpoint_bounds _ _ sourceBound targetBound unit)

/-- A common strict endpoint quadrance bound holds throughout the complete affine segment. -/
theorem normSq_line_lt_of_endpoint_bounds (source target : Basic.Canonical) {bound time : Fraction.Rational}
    (sourceBound : Norm.Basic.normSq source < bound) (targetBound : Norm.Basic.normSq target < bound)
    (timeInside : 0 ≤ time ∧ time ≤ 1) : Norm.Basic.normSq (line source (target - source) time) < bound :=
  (normSq_line_le_of_endpoint_bounds source target
    (Fraction.Order.Basic.le_max_left _ _) (Fraction.Order.Basic.le_max_right _ _) timeInside).trans_lt
      (Fraction.Order.Basic.max_lt sourceBound targetBound)

/-- Rotation carries the real coordinate of an affine segment to the corresponding affine combination.

The identity holds for every rational parameter; no interval restriction is required. -/
theorem rotated_line_real_eq_convex
    (rotation source target : Basic.Canonical) (time : Fraction.Rational) :
    (rotation * line source (target - source) time).re =
      (1 - time) * (rotation * source).re +
        time * (rotation * target).re := by
  simp only [line,
    Cast.ofCoordinate_re,
    Cast.ofCoordinate_im,
    Basic.mul_re,
    Basic.mul_im,
    Basic.add_re,
    Basic.add_im,
    Basic.sub_re,
    Basic.sub_im]
  ring1

/-- Adjacent affine segments with positive forward dot product meet only at their common endpoint.

Both rational parameters lie in the unit interval. Equality of the two
segment points gives a zero nonnegative combination of the forward
vectors. Projection onto the first vector has two nonnegative terms and
positive coefficients, forcing the incoming parameter to one and the
outgoing parameter to zero.
-/
theorem parameters_eq_join_of_forward (first middle last : Basic.Canonical)
    (forward : 0 < (middle - first).re * (last - middle).re +
      (middle - first).im * (last - middle).im)
    {firstTime lastTime : Fraction.Rational}
    (firstInside : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastInside : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : line first (middle - first) firstTime = line middle (last - middle) lastTime) :
    firstTime = 1 ∧ lastTime = 0 := by
  have nonzero : middle - first ≠ 0 := by
    intro zero
    have impossible := forward
    rewrite [zero, Basic.zero_re, Basic.zero_im, Fraction.Field.zero_mul_direct,
      Fraction.Field.zero_mul_direct, Fraction.Field.zero_add] at impossible
    exact impossible.not_ge (Fraction.Order.Basic.le_refl _)
  have positive := Norm.Basic.normSq_pos nonzero
  have projected := congrArg (fun point : Basic.Canonical =>
    point.re * (middle - first).re + point.im * (middle - first).im) same
  have projectionIdentity :
      (1 - firstTime) * Norm.Basic.normSq (middle - first) +
        lastTime * ((middle - first).re * (last - middle).re + (middle - first).im * (last - middle).im) =
      ((line middle (last - middle) lastTime).re * (middle - first).re +
        (line middle (last - middle) lastTime).im * (middle - first).im) -
      ((line first (middle - first) firstTime).re * (middle - first).re +
        (line first (middle - first) firstTime).im * (middle - first).im) := by
    simp only [-eq_self, -iff_self, Norm.Basic.normSq, line, Basic.add_re, Basic.add_im,
      Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have zero : (1 - firstTime) * Norm.Basic.normSq (middle - first) +
      lastTime * ((middle - first).re * (last - middle).re + (middle - first).im * (last - middle).im) = 0 := by
    exact projectionIdentity.trans (by rewrite [projected]; ring1)
  have firstNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.sub_nonneg_direct firstInside.2) positive.le
  have lastNonnegative := Arithmetic.mul_nonneg_direct lastInside.1 forward.le
  have firstBound : (1 - firstTime) * Norm.Basic.normSq (middle - first) ≤ 0 :=
    (show _ = (1 - firstTime) * Norm.Basic.normSq (middle - first) + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) lastNonnegative).trans_eq zero)
  have lastBound : lastTime *
      ((middle - first).re * (last - middle).re + (middle - first).im * (last - middle).im) ≤ 0 :=
    (Fraction.Field.zero_add _).symm.trans_le
      ((Arithmetic.add_le_add_direct firstNonnegative (Fraction.Order.Basic.le_refl _)).trans_eq zero)
  have complementNonpositive := Arithmetic.le_of_mul_le_mul_right_direct
    (firstBound.trans_eq (Fraction.Field.zero_mul_direct _).symm) positive
  have lastNonpositive := Arithmetic.le_of_mul_le_mul_right_direct
    (lastBound.trans_eq (Fraction.Field.zero_mul_direct _).symm) forward
  have complementZero := Fraction.Order.Basic.le_antisymm _ _ complementNonpositive
    (Arithmetic.sub_nonneg_direct firstInside.2)
  constructor
  · calc
      firstTime = 1 - (1 - firstTime) := by ring1
      _ = 1 := by rewrite [complementZero]; ring1
  · exact Fraction.Order.Basic.le_antisymm _ _ lastNonpositive lastInside.1

/-- Adjacent segments close to nonopposing reference directions meet only at their shared endpoint.

Each displacement pays a squared error strictly below half its reference
quadrance. The reference dot product may be zero, so this includes a
right-angle join as well as a straight join.
-/
theorem parameters_eq_join_of_approximations (first middle last firstReference secondReference : Basic.Canonical)
    {firstError secondError : Fraction.Rational}
    (firstClose : Norm.Basic.normSq (middle - first - firstReference) ≤ firstError)
    (secondClose : Norm.Basic.normSq (last - middle - secondReference) ≤ secondError)
    (firstSmall : 2 * firstError < Norm.Basic.normSq firstReference)
    (secondSmall : 2 * secondError < Norm.Basic.normSq secondReference)
    (nonopposing : 0 ≤ firstReference.re * secondReference.re + firstReference.im * secondReference.im)
    {firstTime lastTime : Fraction.Rational}
    (firstInside : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastInside : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : line first (middle - first) firstTime = line middle (last - middle) lastTime) :
    firstTime = 1 ∧ lastTime = 0 := by
  have cancellation : Cast.Path.ofCoordinate (1 - firstTime) * (middle - first) +
      Cast.Path.ofCoordinate lastTime * (last - middle) = 0 := by
    have identity : Cast.Path.ofCoordinate (1 - firstTime) * (middle - first) +
        Cast.Path.ofCoordinate lastTime * (last - middle) =
        line middle (last - middle) lastTime - line first (middle - first) firstTime := by
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
          Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
    exact identity.trans (by rewrite [same]; exact Basic.sub_self _)
  have weights := Norm.Stability.weights_eq_zero_of_close _ _ firstReference secondReference
    firstClose secondClose firstSmall secondSmall nonopposing
    (Arithmetic.sub_nonneg_direct firstInside.2) lastInside.1 cancellation
  constructor
  · calc
      firstTime = 1 - (1 - firstTime) := by ring1
      _ = 1 := by rewrite [weights.1]; ring1
  · exact weights.2

/-- A rational direction with strictly positive projection onto both successive displacements.

The two inequalities refer to the original three points. The retained
direction can therefore be used at their shared corner without replacing
either incident segment or its endpoints.
-/
abbrev ForwardDirection (first middle last : Basic.Canonical) : Type :=
  {direction : Basic.Canonical //
    0 < (middle - first).re * direction.re + (middle - first).im * direction.im ∧
    0 < (last - middle).re * direction.re + (last - middle).im * direction.im}

/-- Endpoint-only intersection excludes a zero incoming displacement. -/
private theorem incoming_ne_zero_of_endpoint_intersection (first middle last : Basic.Canonical)
    (meeting : ∀ {firstTime lastTime : Fraction.Rational},
      0 ≤ firstTime ∧ firstTime ≤ 1 → 0 ≤ lastTime ∧ lastTime ≤ 1 →
      line first (middle - first) firstTime = line middle (last - middle) lastTime →
        firstTime = 1 ∧ lastTime = 0) : middle - first ≠ 0 := by
  intro zero
  have same : first = middle := by
    calc
      first = first + (middle - first) := by rewrite [zero]; exact (add_zero _).symm
      _ = middle := by ring1
  have times := meeting (firstTime := 0) (lastTime := 0) (by decide) (by decide)
    ((line_segment_zero first middle).trans (same.trans (line_segment_zero middle last).symm))
  exact Fraction.Field.zero_ne_one times.1

/-- Endpoint-only intersection excludes collinear incident vectors with nonpositive dot product.

A zero determinant gives a scalar relation between the two vectors. If their
dot product is nonpositive, an explicit strictly positive unit parameter
produces a second intersection, contradicting the retained endpoint law.
-/
private theorem determinant_ne_zero_of_not_forward (first middle last : Basic.Canonical)
    (meeting : ∀ {firstTime lastTime : Fraction.Rational},
      0 ≤ firstTime ∧ firstTime ≤ 1 → 0 ≤ lastTime ∧ lastTime ≤ 1 →
      line first (middle - first) firstTime = line middle (last - middle) lastTime →
        firstTime = 1 ∧ lastTime = 0)
    (notForward : ¬ 0 < (middle - first).re * (last - middle).re +
      (middle - first).im * (last - middle).im) :
    (middle - first).re * (last - middle).im - (middle - first).im * (last - middle).re ≠ 0 := by
  intro determinantZero
  let incoming := middle - first
  let outgoing := last - middle
  let quadrance := Norm.Basic.normSq incoming
  let projection := incoming.re * outgoing.re + incoming.im * outgoing.im
  let denominator := quadrance - projection
  have quadrancePositive : 0 < quadrance :=
    Norm.Basic.normSq_pos (incoming_ne_zero_of_endpoint_intersection first middle last meeting)
  have projectionNonpositive : projection ≤ 0 := Arithmetic.le_of_not_gt_direct notForward
  have denominatorBound : quadrance ≤ denominator :=
    (show quadrance = quadrance - 0 by ring1).trans_le
      (Arithmetic.sub_le_sub_left_direct projectionNonpositive quadrance)
  have denominatorPositive := quadrancePositive.trans_le denominatorBound
  let time := quadrance / denominator
  have timePositive : 0 < time := Field.div_pos_direct quadrancePositive denominatorPositive
  have timeUnit : 0 ≤ time ∧ time ≤ 1 :=
    ⟨timePositive.le, (Field.div_le_iff_pos denominatorPositive).mpr
      (denominatorBound.trans_eq (Fraction.Field.one_mul _).symm)⟩
  have realRelation : quadrance * outgoing.re = projection * incoming.re := by
    have identity : quadrance * outgoing.re = projection * incoming.re - incoming.im *
        (incoming.re * outgoing.im - incoming.im * outgoing.re) := by
      dsimp [quadrance, projection, Norm.Basic.normSq]
      ring1
    exact identity.trans (by rewrite [determinantZero]; ring1)
  have imaginaryRelation : quadrance * outgoing.im = projection * incoming.im := by
    have identity : quadrance * outgoing.im = projection * incoming.im + incoming.re *
        (incoming.re * outgoing.im - incoming.im * outgoing.re) := by
      dsimp [quadrance, projection, Norm.Basic.normSq]
      ring1
    exact identity.trans (by rewrite [determinantZero]; ring1)
  have scaledDifference (source target : Fraction.Rational)
      (relation : quadrance * target = projection * source) : time * (source - target) = source := by
    have identity : quadrance * (source - target) = denominator * source := by
      calc
        _ = quadrance * source - quadrance * target := by ring1
        _ = quadrance * source - projection * source := congrArg (fun value => quadrance * source - value) relation
        _ = denominator * source := by dsimp [denominator]; ring1
    change (quadrance * denominator⁻¹) * (source - target) = source
    calc
      _ = (quadrance * (source - target)) * denominator⁻¹ := by ring1
      _ = (denominator * source) * denominator⁻¹ := congrArg (fun value => value * denominator⁻¹) identity
      _ = source * (denominator * denominator⁻¹) := by ring1
      _ = source := by rewrite [Fraction.Field.mul_inv_cancel denominator denominatorPositive.ne']; ring1
  have realScaled := scaledDifference incoming.re outgoing.re realRelation
  have imaginaryScaled := scaledDifference incoming.im outgoing.im imaginaryRelation
  have scalar_eq {left right : Fraction.Rational} (zero : left - right = 0) : left = right := by
    calc
      left = (left - right) + right := by ring1
      _ = right := by rewrite [zero]; ring1
  have same : line first (middle - first) time = line middle (last - middle) time := by
    apply Basic.ext
    · have identity : (line first (middle - first) time).re - (line middle (last - middle) time).re =
          time * (incoming.re - outgoing.re) - incoming.re := by
        simp only [-eq_self, -iff_self, line, Cast.ofCoordinate_re, Cast.ofCoordinate_im,
          Basic.add_re, Basic.mul_re, Basic.sub_re, Basic.sub_im]
        dsimp [incoming, outgoing]
        ring1
      exact scalar_eq (identity.trans (by rewrite [realScaled]; ring1))
    · have identity : (line first (middle - first) time).im - (line middle (last - middle) time).im =
          time * (incoming.im - outgoing.im) - incoming.im := by
        simp only [-eq_self, -iff_self, line, Cast.ofCoordinate_re, Cast.ofCoordinate_im,
          Basic.add_im, Basic.mul_im, Basic.sub_re, Basic.sub_im]
        dsimp [incoming, outgoing]
        ring1
      exact scalar_eq (identity.trans (by rewrite [imaginaryScaled]; ring1))
  exact timePositive.ne' (meeting timeUnit timeUnit same).2

/-- Compute a common forward direction from endpoint-only intersection of successive segments.

A positive incident dot product uses the incoming vector itself. Otherwise
the nonzero determinant gives a rational solution whose two projections
are exactly one. Both displacements and the inverse determinant are
computed once and shared by the returned coordinates.
-/
def forwardDirection (first middle last : Basic.Canonical)
    (meeting : ∀ {firstTime lastTime : Fraction.Rational},
      0 ≤ firstTime ∧ firstTime ≤ 1 → 0 ≤ lastTime ∧ lastTime ≤ 1 →
      line first (middle - first) firstTime = line middle (last - middle) lastTime →
        firstTime = 1 ∧ lastTime = 0) : ForwardDirection first middle last := by
  let incoming := middle - first
  let outgoing := last - middle
  if forward : 0 < incoming.re * outgoing.re + incoming.im * outgoing.im then
    refine ⟨incoming, ?_, forward.trans_eq (by ring1)⟩
    exact (Norm.Basic.normSq_pos (incoming_ne_zero_of_endpoint_intersection first middle last meeting)).trans_eq
      (show Norm.Basic.normSq incoming = incoming.re * incoming.re + incoming.im * incoming.im by
        dsimp [Norm.Basic.normSq]; ring1)
  else
    let determinant := incoming.re * outgoing.im - incoming.im * outgoing.re
    have nonzero : determinant ≠ 0 := determinant_ne_zero_of_not_forward first middle last meeting forward
    let inverse := determinant⁻¹
    let direction : Basic.Canonical := ⟨(outgoing.im - incoming.im) * inverse,
      (incoming.re - outgoing.re) * inverse⟩
    have firstProjection : incoming.re * direction.re + incoming.im * direction.im = 1 := by
      calc
        _ = determinant * inverse := by dsimp [direction, determinant]; ring1
        _ = 1 := Fraction.Field.mul_inv_cancel determinant nonzero
    have lastProjection : outgoing.re * direction.re + outgoing.im * direction.im = 1 := by
      calc
        _ = determinant * inverse := by dsimp [direction, determinant]; ring1
        _ = 1 := Fraction.Field.mul_inv_cancel determinant nonzero
    exact ⟨direction, (show (0 : Fraction.Rational) < 1 by decide).trans_eq firstProjection.symm,
      (show (0 : Fraction.Rational) < 1 by decide).trans_eq lastProjection.symm⟩

/-- A positive uniform squared-distance floor between the two original closed segments.

Both endpoint pairs and their independent unit parameters remain explicit.
The retained rational bound is executable data with its complete pointwise
lower-distance certificate.
-/
abbrev Separation (first second third fourth : Basic.Canonical) : Type :=
  {bound : Fraction.Rational // 0 < bound ∧
    ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        bound ≤ Norm.Basic.normSq
          (line first (second - first) firstTime - line third (fourth - third) lastTime)}

namespace Separation

/-- A chord paid by the retained separation floor misses the original second closed segment.

Each moved endpoint is close to its own original first-segment endpoint.
Synchronized interpolation preserves their common strict error bound. The
same original pair floor therefore excludes every independent unit point
of the second segment from the moved chord.
-/
theorem disjoint_chord {first second third fourth : Basic.Canonical}
    (prepared : Separation first second third fourth) (movedFirst movedLast : Basic.Canonical)
    (firstClose : Norm.Basic.normSq (movedFirst - first) < prepared.val)
    (lastClose : Norm.Basic.normSq (movedLast - second) < prepared.val)
    (firstTime lastTime : Fraction.Rational)
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    line third (fourth - third) lastTime ≠ line movedFirst (movedLast - movedFirst) firstTime := by
  have interpolated := normSq_line_sub_line_le_of_endpoint_bounds movedFirst movedLast first second
    (Fraction.Order.Basic.le_max_left _ _) (Fraction.Order.Basic.le_max_right _ _) firstUnit
  have upper := interpolated.trans_lt (Fraction.Order.Basic.max_lt firstClose lastClose)
  have reversed := (Norm.Bounds.normSq_sub_symm
    (line first (second - first) firstTime) (line movedFirst (movedLast - movedFirst) firstTime)).trans_lt upper
  intro same
  rewrite [← same] at reversed
  exact reversed.not_ge (prepared.property.2 firstTime lastTime firstUnit lastUnit)

end Separation

/-- The scalar normal reading of the original displacement. -/
private def dot (value normal : Basic.Canonical) : Fraction.Rational :=
  value.re * normal.re + value.im * normal.im

/-- The signed coordinate determinant of the two original directions. -/
private def determinant (first last : Basic.Canonical) : Fraction.Rational :=
  first.re * last.im - first.im * last.re

/-- Normal projection of independent segment points retains their original two scalar parameters. -/
private theorem dot_line_sub (first second third fourth normal : Basic.Canonical)
    (firstTime lastTime : Fraction.Rational) :
    dot (line first (second - first) firstTime - line third (fourth - third) lastTime) normal =
      firstTime * dot (second - first) normal -
        (dot (third - first) normal + lastTime * dot (fourth - third) normal) := by
  simp only [dot, line, Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
    Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  ring1

/-- Reversing the normal reverses the same scalar reading. -/
private theorem dot_neg (value normal : Basic.Canonical) : dot value (-normal) = -dot value normal := by
  simp only [dot, Basic.neg_re, Basic.neg_im]
  ring1

/-- A positive normal gap computes a uniform squared-distance floor for the same original segments.

Cauchy's coordinate inequality bounds the squared scalar gap by the product
of quadrances. The denominator's extra one gives a positive rational
allocation without requiring a nonzero normal as separate data.
-/
private def separation_of_dot_gap (first second third fourth normal : Basic.Canonical)
    (gap : Fraction.Rational) (positive : 0 < gap)
    (reading : ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        gap ≤ dot (line first (second - first) firstTime - line third (fourth - third) lastTime) normal) :
    Separation first second third fourth := by
  let quadrance := Norm.Basic.normSq normal
  let denominator := quadrance + 1
  have denominatorPositive : 0 < denominator :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Norm.Basic.normSq_nonneg normal) (by decide)
  refine ⟨gap ^ 2 / denominator, Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2) denominatorPositive, ?_⟩
  intro firstTime lastTime firstUnit lastUnit
  let difference := line first (second - first) firstTime - line third (fourth - third) lastTime
  apply (Field.div_le_iff_pos denominatorPositive).mpr
  calc
    gap ^ 2 ≤ dot difference normal ^ 2 :=
      Arithmetic.pow_le_pow_direct positive.le (reading firstTime lastTime firstUnit lastUnit) 2
    _ ≤ Norm.Basic.normSq difference * quadrance := Norm.Bounds.gaussian_dot_sq_le_product_normSq difference normal
    _ ≤ Norm.Basic.normSq difference * denominator :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((show quadrance = quadrance + 0 by ring1).trans_le
          (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl quadrance)
            (by decide : (0 : Fraction.Rational) ≤ 1))) (Norm.Basic.normSq_nonneg difference)

/-- A parameter outside the unit interval separates any scalar reading kept within that interval.

The retained normal is reversed only for the upper-side case. Each branch
keeps its own strictly positive scalar gap and original point difference.
-/
private def separation_of_outside (first second third fourth normal : Basic.Canonical)
    (cut : Fraction.Rational) (outside : ¬(0 ≤ cut ∧ cut ≤ 1))
    (inside : ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        let reading := dot (line first (second - first) firstTime - line third (fourth - third) lastTime) normal
        0 ≤ reading + cut ∧ reading + cut ≤ 1) : Separation first second third fourth := by
  if below : cut < 0 then
    apply separation_of_dot_gap first second third fourth normal (0 - cut) (Arithmetic.sub_pos_direct below)
    intro firstTime lastTime firstUnit lastUnit
    exact (Arithmetic.sub_le_sub_right_direct (inside firstTime lastTime firstUnit lastUnit).1 cut).trans_eq
      (by ring1)
  else
    have nonnegative : 0 ≤ cut := Arithmetic.le_of_not_gt_direct below
    have above : 1 < cut := Arithmetic.lt_of_not_ge_direct (fun bounded => outside ⟨nonnegative, bounded⟩)
    apply separation_of_dot_gap first second third fourth (-normal) (cut - 1) (Arithmetic.sub_pos_direct above)
    intro firstTime lastTime firstUnit lastUnit
    have bound := Arithmetic.sub_le_sub_left_direct (inside firstTime lastTime firstUnit lastUnit).2 cut
    exact bound.trans_eq ((show cut -
      (dot (line first (second - first) firstTime - line third (fourth - third) lastTime) normal + cut) =
        -dot (line first (second - first) firstTime - line third (fourth - third) lastTime) normal by ring1).trans
          (dot_neg _ normal).symm)

/-- A nonzero direction determinant solves both original intersection-coordinate equations. -/
private theorem intersection_coordinates (first last displacement : Basic.Canonical) (inverse : Fraction.Rational)
    (inverseLaw : determinant first last * inverse = 1) :
    let firstTime := determinant displacement last * inverse
    let lastTime := determinant displacement first * inverse
    firstTime * first.re - lastTime * last.re = displacement.re ∧
      firstTime * first.im - lastTime * last.im = displacement.im := by
  constructor
  · calc
      _ = displacement.re * (determinant first last * inverse) := by
        dsimp [determinant]
        ring1
      _ = displacement.re := by rewrite [inverseLaw]; ring1
  · calc
      _ = displacement.im * (determinant first last * inverse) := by
        dsimp [determinant]
        ring1
      _ = displacement.im := by rewrite [inverseLaw]; ring1

/-- A zero scalar difference identifies the two retained rational readings. -/
private theorem scalar_eq_of_sub_eq_zero {first last : Fraction.Rational} (zero : first - last = 0) :
    first = last := by
  calc
    first = (first - last) + last := by ring1
    _ = last := by rewrite [zero]; ring1

/-- Cached transverse directions compute a positive separation of their original disjoint segments.

The determinant and three original displacements are value arguments with
matching laws. One inverse gives the exact line-crossing parameters. At
least one lies outside the unit interval, and its normalized normal gives
a positive distance floor without reconstructing those cached vectors.
-/
private def separation_transverse
    (first second third fourth firstDirection lastDirection displacement : Basic.Canonical)
    (firstEq : firstDirection = second - first) (lastEq : lastDirection = fourth - third)
    (displacementEq : displacement = third - first) (det : Fraction.Rational)
    (detEq : det = determinant firstDirection lastDirection) (nonzero : det ≠ 0)
    (disjoint : ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        line first (second - first) firstTime ≠ line third (fourth - third) lastTime) :
    Separation first second third fourth := by
  let inverse := det⁻¹
  let firstTime := determinant displacement lastDirection * inverse
  let lastTime := determinant displacement firstDirection * inverse
  have inverseLaw : determinant firstDirection lastDirection * inverse = 1 := by
    rewrite [← detEq]
    exact Fraction.Field.mul_inv_cancel det nonzero
  have solutions := intersection_coordinates firstDirection lastDirection displacement inverse inverseLaw
  have meeting : line first (second - first) firstTime = line third (fourth - third) lastTime := by
    apply Basic.ext
    · apply scalar_eq_of_sub_eq_zero
      have expression : (line first (second - first) firstTime).re -
          (line third (fourth - third) lastTime).re =
          firstTime * firstDirection.re - lastTime * lastDirection.re - displacement.re := by
        rewrite [firstEq, lastEq, displacementEq]
        simp only [line, Basic.add_re, Basic.mul_re, Basic.sub_re, Basic.sub_im,
          Cast.ofCoordinate_re, Cast.ofCoordinate_im]
        ring1
      exact expression.trans (by rewrite [solutions.1]; ring1)
    · apply scalar_eq_of_sub_eq_zero
      have expression : (line first (second - first) firstTime).im -
          (line third (fourth - third) lastTime).im =
          firstTime * firstDirection.im - lastTime * lastDirection.im - displacement.im := by
        rewrite [firstEq, lastEq, displacementEq]
        simp only [line, Basic.add_im, Basic.mul_im, Basic.sub_re, Basic.sub_im,
          Cast.ofCoordinate_re, Cast.ofCoordinate_im]
        ring1
      exact expression.trans (by rewrite [solutions.2]; ring1)
  if firstInside : 0 ≤ firstTime ∧ firstTime ≤ 1 then
    have lastOutside : ¬(0 ≤ lastTime ∧ lastTime ≤ 1) :=
      fun lastInside => disjoint firstTime lastTime firstInside lastInside meeting
    let normal : Basic.Canonical := ⟨firstDirection.im * inverse, -firstDirection.re * inverse⟩
    have firstProjection : dot firstDirection normal = 0 := by dsimp [dot, normal]; ring1
    have lastProjection : dot lastDirection normal = -1 := by
      calc
        _ = -(determinant firstDirection lastDirection * inverse) := by dsimp [dot, normal, determinant]; ring1
        _ = -1 := congrArg Neg.neg inverseLaw
    have offsetProjection : dot displacement normal = lastTime := by
      dsimp [dot, normal, lastTime, determinant]
      ring1
    apply separation_of_outside first second third fourth normal lastTime lastOutside
    intro parameter target firstUnit lastUnit
    have reading : dot (line first (second - first) parameter - line third (fourth - third) target) normal +
        lastTime = target := by
      rewrite [dot_line_sub, ← firstEq, ← lastEq, ← displacementEq, firstProjection, lastProjection, offsetProjection]
      ring1
    exact ⟨lastUnit.1.trans_eq reading.symm, reading.trans_le lastUnit.2⟩
  else
    let normal : Basic.Canonical := ⟨lastDirection.im * inverse, -lastDirection.re * inverse⟩
    have firstProjection : dot firstDirection normal = 1 := by
      calc
        _ = determinant firstDirection lastDirection * inverse := by dsimp [dot, normal, determinant]; ring1
        _ = 1 := inverseLaw
    have lastProjection : dot lastDirection normal = 0 := by dsimp [dot, normal]; ring1
    have offsetProjection : dot displacement normal = firstTime := by
      dsimp [dot, normal, firstTime, determinant]
      ring1
    apply separation_of_outside first second third fourth normal firstTime firstInside
    intro parameter target firstUnit lastUnit
    have reading : dot (line first (second - first) parameter - line third (fourth - third) target) normal +
        firstTime = parameter := by
      rewrite [dot_line_sub, ← firstEq, ← lastEq, ← displacementEq, firstProjection, lastProjection, offsetProjection]
      ring1
    exact ⟨firstUnit.1.trans_eq reading.symm, reading.trans_le firstUnit.2⟩

/-- A collinear displacement is recovered by its normalized projection onto the original nonzero direction.

The inverse quadrance is retained as a value with its exact scalar law.
Both coordinates follow the determinant-zero relation and use that same
inverse, independently of the original source point.
-/
private theorem line_at_projection (source direction displacement : Basic.Canonical) (inverse : Fraction.Rational)
    (inverseLaw : Norm.Basic.normSq direction * inverse = 1) (collinear : determinant direction displacement = 0) :
    line source direction (dot displacement direction * inverse) = source + displacement := by
  have realRelation : Norm.Basic.normSq direction * displacement.re = dot displacement direction * direction.re := by
    calc
      _ = dot displacement direction * direction.re - direction.im * determinant direction displacement := by
        dsimp [Norm.Basic.normSq, dot, determinant]
        ring1
      _ = _ := by rewrite [collinear]; ring1
  have imaginaryRelation : Norm.Basic.normSq direction * displacement.im =
      dot displacement direction * direction.im := by
    calc
      _ = dot displacement direction * direction.im + direction.re * determinant direction displacement := by
        dsimp [Norm.Basic.normSq, dot, determinant]
        ring1
      _ = _ := by rewrite [collinear]; ring1
  have coefficient (value component : Fraction.Rational)
      (relation : Norm.Basic.normSq direction * value = dot displacement direction * component) :
      (dot displacement direction * inverse) * component = value := by
    calc
      _ = (dot displacement direction * component) * inverse := by ring1
      _ = (Norm.Basic.normSq direction * value) * inverse := congrArg (fun scalar => scalar * inverse) relation.symm
      _ = value * (Norm.Basic.normSq direction * inverse) := by ring1
      _ = value := by rewrite [inverseLaw]; ring1
  apply Basic.ext
  · apply scalar_eq_of_sub_eq_zero
    have expression : (line source direction (dot displacement direction * inverse)).re -
        (source + displacement).re = (dot displacement direction * inverse) * direction.re - displacement.re := by
      simp only [line, Basic.add_re, Basic.mul_re, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1
    exact expression.trans (by rewrite [coefficient displacement.re direction.re realRelation]; ring1)
  · apply scalar_eq_of_sub_eq_zero
    have expression : (line source direction (dot displacement direction * inverse)).im -
        (source + displacement).im = (dot displacement direction * inverse) * direction.im - displacement.im := by
      simp only [line, Basic.add_im, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1
    exact expression.trans (by rewrite [coefficient displacement.im direction.im imaginaryRelation]; ring1)

/-- A zero direction determinant constructs an exact scalar parameter on the original nonstationary line.

The original direction is nonzero. Its normalized projection supplies the
parameter, and the same retained inverse quadrance certifies the point
identity. No unit-interval condition is imposed on that parameter.
-/
theorem parameter_of_determinant_zero (source direction displacement : Basic.Canonical)
    (nonzero : direction ≠ 0)
    (collinear : direction.re * displacement.im - direction.im * displacement.re = 0) :
    ∃ parameter : Fraction.Rational, line source direction parameter = source + displacement := by
  let inverse := (Norm.Basic.normSq direction)⁻¹
  have inverseLaw : Norm.Basic.normSq direction * inverse = 1 :=
    Fraction.Field.mul_inv_cancel _ (Norm.Basic.normSq_pos nonzero).ne'
  exact ⟨dot displacement direction * inverse,
    line_at_projection source direction displacement inverse inverseLaw collinear⟩

/-- A rational parameter outside the closed unit interval lies strictly below zero or strictly above one. -/
private theorem outside_cases {value : Fraction.Rational} (outside : ¬(0 ≤ value ∧ value ≤ 1)) :
    value < 0 ∨ 1 < value := by
  by_cases below : value < 0
  · exact Or.inl below
  · exact Or.inr (Arithmetic.lt_of_not_ge_direct
      (fun bounded => outside ⟨Arithmetic.le_of_not_gt_direct below, bounded⟩))

/-- Opposite scalar parameters on one original line give an explicit unit-parameter crossing of its source.

The normalized coordinate of zero lies between the two retained scalar
parameters. Interpolation of their actual segment points therefore meets
the original source, with its original endpoint identities preserved.
-/
private theorem zero_between_line_points (first second third fourth : Basic.Canonical)
    {firstTime lastTime : Fraction.Rational} (firstNegative : firstTime < 0) (lastPositive : 0 < lastTime)
    (firstEq : line first (second - first) firstTime = third)
    (lastEq : line first (second - first) lastTime = fourth) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧ line third (fourth - third) time = first := by
  let time := (0 - firstTime) / (lastTime - firstTime)
  have ordered := firstNegative.trans lastPositive
  have unit := Field.fraction_inside ordered ⟨firstNegative.le, lastPositive.le⟩
  have parameter : firstTime + time * (lastTime - firstTime) = 0 := by
    dsimp [time]
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct ordered).ne']
    ring1
  have reading := (congrArg₂ (fun source target => line source (target - source) time)
    firstEq.symm lastEq.symm).trans (line_between first second firstTime lastTime time)
  exact ⟨time, unit, reading.trans ((congrArg (line first (second - first)) parameter).trans (line_zero _ _))⟩

/-- Cached collinear directions compute the strict interval gap forced by original segment disjointness.

A shared inverse quadrance recovers both original endpoints on the first
line. Opposite outside parameters would explicitly cross its source, so
both retained parameters lie on the same side of the unit interval.
-/
private def separation_collinear
    (first second third fourth firstDirection lastDirection displacement : Basic.Canonical)
    (firstEq : firstDirection = second - first) (lastEq : lastDirection = fourth - third)
    (displacementEq : displacement = third - first) (nonzero : firstDirection ≠ 0)
    (parallel : determinant firstDirection lastDirection = 0) (offset : determinant displacement firstDirection = 0)
    (disjoint : ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        line first (second - first) firstTime ≠ line third (fourth - third) lastTime) :
    Separation first second third fourth := by
  let quadrance := Norm.Basic.normSq firstDirection
  let inverse := quadrance⁻¹
  let lastDisplacement := displacement + lastDirection
  let firstParameter := dot displacement firstDirection * inverse
  let lastParameter := dot lastDisplacement firstDirection * inverse
  let normal : Basic.Canonical := ⟨firstDirection.re * inverse, firstDirection.im * inverse⟩
  have inverseLaw : Norm.Basic.normSq firstDirection * inverse = 1 :=
    Fraction.Field.mul_inv_cancel _ (Norm.Basic.normSq_pos nonzero).ne'
  have firstCollinear : determinant firstDirection displacement = 0 := by
    calc
      _ = -determinant displacement firstDirection := by dsimp [determinant]; ring1
      _ = 0 := by rewrite [offset]; ring1
  have lastCollinear : determinant firstDirection lastDisplacement = 0 := by
    calc
      _ = determinant firstDirection displacement + determinant firstDirection lastDirection := by
        simp only [lastDisplacement, determinant, Basic.add_re, Basic.add_im]
        ring1
      _ = 0 := by rewrite [firstCollinear, parallel]; ring1
  have firstReading : line first (second - first) firstParameter = third := by
    have reading := line_at_projection first firstDirection displacement inverse inverseLaw firstCollinear
    exact ((congrArg (fun direction => line first direction firstParameter) firstEq).symm.trans reading).trans
      (by rewrite [displacementEq]; ring1)
  have lastReading : line first (second - first) lastParameter = fourth := by
    have reading := line_at_projection first firstDirection lastDisplacement inverse inverseLaw lastCollinear
    exact ((congrArg (fun direction => line first direction lastParameter) firstEq).symm.trans reading).trans
      (by dsimp [lastDisplacement]; rewrite [displacementEq, lastEq]; ring1)
  have firstOutside : ¬(0 ≤ firstParameter ∧ firstParameter ≤ 1) := by
    intro unit
    exact disjoint firstParameter 0 unit (by decide) (firstReading.trans (line_zero _ _).symm)
  have lastOutside : ¬(0 ≤ lastParameter ∧ lastParameter ≤ 1) := by
    intro unit
    exact disjoint lastParameter 1 unit (by decide) (lastReading.trans (line_one third fourth).symm)
  have firstProjection : dot firstDirection normal = 1 := by
    calc
      _ = Norm.Basic.normSq firstDirection * inverse := by dsimp [dot, normal, Norm.Basic.normSq]; ring1
      _ = 1 := inverseLaw
  have offsetProjection : dot displacement normal = firstParameter := by
    dsimp [dot, normal, firstParameter]
    ring1
  have lastProjection : dot lastDirection normal = lastParameter - firstParameter := by
    simp only [dot, normal, firstParameter, lastParameter, lastDisplacement, Basic.add_re, Basic.add_im]
    ring1
  have projection (parameter target : Fraction.Rational) :
      dot (line first (second - first) parameter - line third (fourth - third) target) normal =
        parameter - (firstParameter + target * (lastParameter - firstParameter)) := by
    rewrite [dot_line_sub, ← firstEq, ← lastEq, ← displacementEq,
      firstProjection, offsetProjection, lastProjection]
    ring1
  if firstNegative : firstParameter < 0 then
    have lastNegative : lastParameter < 0 := by
      rcases outside_cases lastOutside with negative | above
      · exact negative
      · obtain ⟨time, unit, meeting⟩ := zero_between_line_points first second third fourth firstNegative
          ((show (0 : Fraction.Rational) < 1 by decide).trans above) firstReading lastReading
        exact (disjoint 0 time (by decide) unit ((line_zero _ _).trans meeting.symm)).elim
    apply separation_of_dot_gap first second third fourth normal (0 - max firstParameter lastParameter)
      (Arithmetic.sub_pos_direct (Basic.max_lt firstNegative lastNegative))
    intro parameter target firstUnit lastUnit
    have interval := Box.coordinate_between
      ⟨Basic.min_le_left firstParameter lastParameter, Basic.le_max_left firstParameter lastParameter⟩
      ⟨Basic.min_le_right firstParameter lastParameter, Basic.le_max_right firstParameter lastParameter⟩ lastUnit
    exact (Arithmetic.sub_le_sub_direct firstUnit.1 interval.2).trans_eq (projection parameter target).symm
  else
    have firstAbove : 1 < firstParameter := Arithmetic.lt_of_not_ge_direct
      (fun bounded => firstOutside ⟨Arithmetic.le_of_not_gt_direct firstNegative, bounded⟩)
    have lastAbove : 1 < lastParameter := by
      rcases outside_cases lastOutside with negative | above
      · obtain ⟨time, unit, meeting⟩ := zero_between_line_points first second fourth third negative
          ((show (0 : Fraction.Rational) < 1 by decide).trans firstAbove) lastReading firstReading
        have reverseUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
          ⟨Arithmetic.sub_nonneg_direct unit.2,
            (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
        have originalMeeting := (line_zero first (second - first)).trans
          (meeting.symm.trans (line_reverse fourth third time).symm)
        exact (disjoint 0 (1 - time) (by decide) reverseUnit originalMeeting).elim
      · exact above
    apply separation_of_dot_gap first second third fourth (-normal) (min firstParameter lastParameter - 1)
      (Arithmetic.sub_pos_direct (Basic.lt_min firstAbove lastAbove))
    intro parameter target firstUnit lastUnit
    have interval := Box.coordinate_between
      ⟨Basic.min_le_left firstParameter lastParameter, Basic.le_max_left firstParameter lastParameter⟩
      ⟨Basic.min_le_right firstParameter lastParameter, Basic.le_max_right firstParameter lastParameter⟩ lastUnit
    have reversed : dot (line first (second - first) parameter - line third (fourth - third) target) (-normal) =
        firstParameter + target * (lastParameter - firstParameter) - parameter :=
      (dot_neg _ normal).trans ((congrArg Neg.neg (projection parameter target)).trans (by ring1))
    exact (Arithmetic.sub_le_sub_direct interval.1 firstUnit.2).trans_eq reversed.symm

/-- Cached parallel directions retain either their transverse offset or their collinear interval gap.

A nonzero transverse offset is constant along both original segments.
Its sign chooses the normal orientation; a zero offset uses the same
original direction cache in the collinear construction.
-/
private def separation_parallel
    (first second third fourth firstDirection lastDirection displacement : Basic.Canonical)
    (firstEq : firstDirection = second - first) (lastEq : lastDirection = fourth - third)
    (displacementEq : displacement = third - first) (nonzero : firstDirection ≠ 0)
    (parallel : determinant firstDirection lastDirection = 0)
    (disjoint : ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        line first (second - first) firstTime ≠ line third (fourth - third) lastTime) :
    Separation first second third fourth := by
  let offset := determinant displacement firstDirection
  if sameLine : offset = 0 then
    exact separation_collinear first second third fourth firstDirection lastDirection displacement
      firstEq lastEq displacementEq nonzero parallel sameLine disjoint
  else
    let normal : Basic.Canonical := ⟨firstDirection.im, -firstDirection.re⟩
    have firstProjection : dot firstDirection normal = 0 := by dsimp [dot, normal]; ring1
    have lastProjection : dot lastDirection normal = 0 := by
      calc
        _ = -determinant firstDirection lastDirection := by dsimp [dot, normal, determinant]; ring1
        _ = 0 := by rewrite [parallel]; ring1
    have offsetProjection : dot displacement normal = offset := by dsimp [dot, normal, offset, determinant]; ring1
    have reading (firstTime lastTime : Fraction.Rational) :
        dot (line first (second - first) firstTime - line third (fourth - third) lastTime) normal = 0 - offset := by
      rewrite [dot_line_sub, ← firstEq, ← lastEq, ← displacementEq,
        firstProjection, lastProjection, offsetProjection]
      ring1
    if below : offset < 0 then
      apply separation_of_dot_gap first second third fourth normal (0 - offset) (Arithmetic.sub_pos_direct below)
      intro firstTime lastTime _firstUnit _lastUnit
      exact (Basic.le_refl (0 - offset)).trans_eq (reading firstTime lastTime).symm
    else
      have offsetNonnegative : 0 ≤ offset := Arithmetic.le_of_not_gt_direct below
      have positive : 0 < offset := ⟨offsetNonnegative,
        fun reverse => sameLine (Basic.le_antisymm _ _ reverse offsetNonnegative)⟩
      apply separation_of_dot_gap first second third fourth (-normal) offset positive
      intro firstTime lastTime _firstUnit _lastUnit
      have reversed := (dot_neg
        (line first (second - first) firstTime - line third (fourth - third) lastTime) normal).trans
          ((congrArg Neg.neg (reading firstTime lastTime)).trans (by ring1 : -(0 - offset) = offset))
      exact (Basic.le_refl offset).trans_eq reversed.symm

/-- Compute a positive squared-distance floor between disjoint original closed rational segments.

The first segment has nonzero direction; the second may be stationary.
Three retained displacement vectors and one determinant choose transverse,
parallel-offset or collinear geometry. All branches give an executable
rational floor for independent unit parameters on the original segments.
-/
def separation (first second third fourth : Basic.Canonical) (firstNonzero : second - first ≠ 0)
    (disjoint : ∀ (firstTime lastTime : Fraction.Rational),
      (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        line first (second - first) firstTime ≠ line third (fourth - third) lastTime) :
    Separation first second third fourth := by
  let firstDirection := second - first
  let lastDirection := fourth - third
  let displacement := third - first
  let det := determinant firstDirection lastDirection
  if parallel : det = 0 then
    exact separation_parallel first second third fourth firstDirection lastDirection displacement
      rfl rfl rfl firstNonzero parallel disjoint
  else
    exact separation_transverse first second third fourth firstDirection lastDirection displacement
      rfl rfl rfl det rfl parallel disjoint

/-- The stationary original affine segment reads its same source at every rational parameter. -/
private theorem stationary_line (center : Basic.Canonical) (time : Fraction.Rational) :
    line center (center - center) time = center := by
  unfold line
  ring1

/-- A point apart from the same closed segment has a computed original segment-separation certificate.

A stationary source uses its exact positive point quadrance. Otherwise
the existing executable segment separation uses the original endpoint
pair and a stationary query segment, without a replacement geometry owner.
-/
def separationFromPoint (first last center : Basic.Canonical)
    (apart : ∀ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) → line first (last - first) time ≠ center) :
    Separation first last center center := by
  by_cases stationary : last = first
  · have different := apart 0 (by decide)
    rewrite [line_zero] at different
    have nonzero : first - center ≠ 0 := by
      intro zero
      apply different
      calc
        first = (first - center) + center := by ring1
        _ = center := by rewrite [zero]; ring1
    refine ⟨Norm.Basic.normSq (first - center), Norm.Basic.normSq_pos nonzero, ?_⟩
    intro firstTime lastTime _firstUnit _lastUnit
    rewrite [stationary, stationary_line, stationary_line]
    exact Fraction.Order.Basic.le_refl _
  · have nonzero : last - first ≠ 0 := by
      intro zero
      apply stationary
      calc
        last = (last - first) + first := by ring1
        _ = first := by rewrite [zero]; ring1
    exact separation first last center center nonzero (by
      intro firstTime lastTime firstUnit _lastUnit
      rewrite [stationary_line]
      exact apart firstTime firstUnit)

/-- A stationary segment retains its exact point-to-query quadrance as the computed separation floor.

This scalar readback exposes the numerical branch result while keeping the
original constructor implementation private to its module.
-/
theorem separationFromPoint_self (point center : Basic.Canonical)
    (apart : ∀ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) → line point (point - point) time ≠ center) :
    (separationFromPoint point point center apart).val = Norm.Basic.normSq (point - center) := by
  unfold separationFromPoint
  rewrite [dite_eq_left rfl]
  rfl

/-- A symmetric pair of paid queries crossing the original nonstationary segment from right to left.

The original endpoints and strict unit parameter determine the selected
line point and signed cross reading.
Both queries retain strict squared-distance payment to the same allowance;
their pair and all scalar guarantees belong to these original endpoints.
-/
abbrev CrossingQueries (first last : Basic.Canonical) (parameter allowance : Fraction.Rational) :=
  {queries : Basic.Canonical × Basic.Canonical // (0 < parameter ∧ parameter < 1) ∧
    queries.1 + queries.2 = line first (last - first) parameter + line first (last - first) parameter ∧
    0 < (last - first).re * (queries.2 - first).im - (last - first).im * (queries.2 - first).re ∧
      Norm.Basic.normSq (queries.1 - line first (last - first) parameter) < allowance ∧
        Norm.Basic.normSq (queries.2 - line first (last - first) parameter) < allowance}

/-- Compute symmetric crossing queries paid by a positive allowance on the original nonstationary segment.

The nonzero original displacement supplies a left normal. One positive
width divides the retained allowance by the displacement quadrance plus
that allowance and one. Both queries reuse the same selected point and scaled
normal; their exact scalar readbacks prove strict payment and orientation.
-/
def crossingQueries (first last : Basic.Canonical) (parameter allowance : Fraction.Rational)
    (nonzero : last - first ≠ 0) (interior : 0 < parameter ∧ parameter < 1)
    (allowancePositive : 0 < allowance) : CrossingQueries first last parameter allowance := by
  let direction := last - first
  let center := line first direction parameter
  let normal : Basic.Canonical := ⟨-direction.im, direction.re⟩
  let quadrance := Norm.Basic.normSq direction
  let denominator := quadrance + allowance + 1
  let width := allowance / denominator
  let displacement := Path.ofCoordinate width * normal
  let right := center - displacement
  let left := center + displacement
  have quadrancePositive : 0 < quadrance := Norm.Basic.normSq_pos nonzero
  have denominatorPositive : 0 < denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_nonneg_of_pos_direct quadrancePositive.1 allowancePositive) (by decide)
  have allowanceBelow : allowance < denominator := Arithmetic.lt_of_sub_pos_direct
    ((Arithmetic.add_pos_of_nonneg_of_pos_direct
      quadrancePositive.1 (by decide : (0 : Fraction.Rational) < 1)).trans_eq
        (by dsimp only [denominator]; ring1))
  have quadranceBelow : quadrance < denominator := Arithmetic.lt_of_sub_pos_direct
    ((Arithmetic.add_pos_of_pos_of_nonneg_direct
      allowancePositive (by decide : (0 : Fraction.Rational) ≤ 1)).trans_eq
        (by dsimp only [denominator]; ring1))
  have widthPositive : 0 < width := Field.div_pos_direct allowancePositive denominatorPositive
  have widthSmall : width < 1 := by
    apply (Field.div_lt_iff_pos denominatorPositive).mpr
    exact allowanceBelow.trans_eq (by ring1)
  have paidProduct : width * denominator = allowance :=
    Fraction.Field.div_mul_cancel_of_ne allowance denominator denominatorPositive.ne'
  have weightedBelow : width * quadrance < allowance :=
    (Arithmetic.mul_lt_mul_of_pos_left_direct widthPositive quadranceBelow).trans_eq paidProduct
  have squareBound : width ^ 2 * quadrance ≤ width * quadrance := by
    calc
      _ = width * (width * quadrance) := by ring1
      _ ≤ 1 * (width * quadrance) := Arithmetic.mul_le_mul_of_nonneg_right_direct widthSmall.1
        (Arithmetic.mul_nonneg_direct widthPositive.1 quadrancePositive.1)
      _ = _ := by ring1
  have squareBelow := squareBound.trans_lt weightedBelow
  have centered : right + left = center + center := by
    dsimp only [right, left]
    ring1
  have leftReading : (last - first).re * (left - first).im - (last - first).im * (left - first).re =
      width * quadrance := by
    simp only [-eq_self, -iff_self, left, center, displacement,
      normal, direction, quadrance, Norm.Basic.normSq, line, Basic.add_re, Basic.add_im,
      Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have rightDistance : Norm.Basic.normSq (right - center) = width ^ 2 * quadrance := by
    simp only [-eq_self, -iff_self, right, displacement, normal, quadrance, Norm.Basic.normSq,
      Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have leftDistance : Norm.Basic.normSq (left - center) = width ^ 2 * quadrance := by
    simp only [-eq_self, -iff_self, left, displacement, normal, quadrance, Norm.Basic.normSq,
      Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  exact ⟨(right, left), interior, centered,
    (Arithmetic.mul_pos_direct widthPositive quadrancePositive).trans_eq leftReading.symm,
    rightDistance.trans_lt squareBelow, leftDistance.trans_lt squareBelow⟩

/-- The computed segment queries retain the same selected point and one common scaled left normal.

The exact allowance and original displacement quadrance determine one
width. This complete pair readback avoids reducing the proof-bearing
constructor when clients inspect either original query value.
-/
theorem crossingQueries_read (first last : Basic.Canonical) (parameter allowance : Fraction.Rational)
    (nonzero : last - first ≠ 0) (interior : 0 < parameter ∧ parameter < 1)
    (allowancePositive : 0 < allowance) :
    let direction := last - first
    let width := allowance / (Norm.Basic.normSq direction + allowance + 1)
    let normal : Basic.Canonical := ⟨-direction.im, direction.re⟩
    let displacement := Path.ofCoordinate width * normal
    (crossingQueries first last parameter allowance nonzero interior allowancePositive).val =
      (line first (last - first) parameter - displacement, line first (last - first) parameter + displacement) := by
  unfold crossingQueries
  exact Prod.ext rfl rfl

end Purelib.Geometry.Rational.Affine.Segment

public section

namespace Purelib.Geometry.Rational.Affine.Segment

open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Fraction.Order

/-- The product determinant is bounded by every affine reading and its retained direction.

Multiplying the affine reading by the conjugate direction preserves the
same imaginary coordinate determinant at every rational clock. Squared
magnitude bounds that coordinate without selecting a closest point.
-/
theorem imaginary_mul_conj_sq_le_line (first last : Basic.Canonical) (time : Fraction.Rational) :
    (first * Basic.conj last).im ^ 2 ≤
      Norm.Basic.normSq (line first (last - first) time) * Norm.Basic.normSq (last - first) := by
  let value := line first (last - first) time * Basic.conj (last - first)
  have same : value.im = (first * Basic.conj last).im := by
    dsimp [value, line]
    simp only [Basic.conj, Basic.sub_re, Basic.sub_im]
    ring1
  have coordinate := Norm.Bounds.projection_sq_le_normSq_mul (⟨0, 1⟩ : Basic.Canonical) value
  have bounded : value.im ^ 2 ≤ Norm.Basic.normSq value := by
    change (0 * value.re + 1 * value.im) ^ 2 ≤ (0 * 0 + 1 * 1) * Norm.Basic.normSq value at coordinate
    simpa only [zero_mul, one_mul, zero_add] using coordinate
  exact (congrArg (fun scalar : Fraction.Rational => scalar ^ 2) same).symm.trans_le
    (bounded.trans_eq (by dsimp only [value]; rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_conj]))

/-- Compute one positive affine-chord quadrance floor for perpendicular unit power targets.

The original recursive power-displacement coefficient is evaluated on
the fixed disk of squared radius eight. The added unit keeps the
retained denominator positive even at exponent zero.
-/
def powerChordFloor (exponent : Nat) : Fraction.Rational :=
  1 / (40 * (Power.Bounds.ApproximationQuotientVariation.powerSlope 8 exponent + 1))

/-- The finite power-chord floor is positive at every exponent. -/
theorem powerChordFloor_pos (exponent : Nat) : 0 < powerChordFloor exponent :=
  Field.div_pos_direct (by decide)
    (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 40) (by decide))
      (Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Power.Bounds.ApproximationQuotientVariation.powerSlope_nonnegative (by decide) exponent) (by decide)))

/-- Two finite observations near perpendicular unit power targets have a uniform affine-line floor.

Both squared power residuals are at most one over 32. The same original
power-displacement coefficient pays the product determinant, and the
actual endpoint difference pays every affine clock. This includes all
segment clocks without replacing either observation by an exact root.
-/
theorem normSq_line_lower_of_power_residual {first last firstTarget lastTarget : Basic.Canonical}
    {exponent : Nat} (positive : 0 < exponent)
    (firstUnit : Norm.Basic.normSq firstTarget = 1) (lastUnit : Norm.Basic.normSq lastTarget = 1)
    (perpendicular : (firstTarget * Basic.conj lastTarget).im ^ 2 = 1)
    (firstResidual : Norm.Basic.normSq (first ^ exponent - firstTarget) ≤ (1 / 32 : Fraction.Rational))
    (lastResidual : Norm.Basic.normSq (last ^ exponent - lastTarget) ≤ (1 / 32 : Fraction.Rational))
    (time : Fraction.Rational) :
    powerChordFloor exponent ≤ Norm.Basic.normSq (line first (last - first) time) := by
  let slope := Power.Bounds.ApproximationQuotientVariation.powerSlope 8 exponent
  let reading := Norm.Basic.normSq (line first (last - first) time)
  have slopeNonnegative : 0 ≤ slope :=
    Power.Bounds.ApproximationQuotientVariation.powerSlope_nonnegative (by decide) exponent
  have residualSmall : (1 / 32 : Fraction.Rational) ≤ 1 / 4 := by
    change 1 / ((32 : Nat) : Fraction.Rational) ≤ (1 / 4 : Fraction.Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 32]
    decide
  have firstBound : Norm.Basic.normSq first ≤ (5 / 2 : Fraction.Rational) :=
    Power.Residual.Bounds.normSq_le_five_halves_of_power_residual positive firstUnit
      (firstResidual.trans residualSmall)
  have lastBound : Norm.Basic.normSq last ≤ (5 / 2 : Fraction.Rational) :=
    Power.Residual.Bounds.normSq_le_five_halves_of_power_residual positive lastUnit
      (lastResidual.trans residualSmall)
  have productBound : Norm.Basic.normSq (first * Basic.conj last) ≤ (8 : Fraction.Rational) := by
    calc
      _ = Norm.Basic.normSq first * Norm.Basic.normSq last := by
        rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_conj]
      _ ≤ (5 / 2 : Fraction.Rational) * (5 / 2 : Fraction.Rational) :=
        (Arithmetic.mul_le_mul_of_nonneg_right_direct firstBound (Norm.Basic.normSq_nonneg _)).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound (by decide))
      _ ≤ 8 := by decide
  have directionBound : Norm.Basic.normSq (last - first) ≤ (10 : Fraction.Rational) :=
    (Norm.Bounds.normSq_sub_le_two _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct lastBound firstBound) (by decide)).trans_eq (by decide))
  have determinant := Power.Bounds.imaginary_mul_conj_pow_lower exponent firstUnit lastUnit
    perpendicular firstResidual lastResidual
  have powerVariation := Power.Bounds.imaginary_pow_sq_le (by decide : (0 : Fraction.Rational) ≤ 8)
    exponent productBound
  have lineBound := imaginary_mul_conj_sq_le_line first last time
  have slopeLe : slope ≤ slope + 1 := by
    calc
      slope = slope + 0 := by ring1
      _ ≤ slope + 1 := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) (by decide)
  have quarter : (1 / 4 : Fraction.Rational) ≤ 10 * (slope + 1) * reading := by
    calc
      (1 / 4 : Fraction.Rational) ≤ ((first * Basic.conj last) ^ exponent).im ^ 2 := determinant
      _ ≤ slope * (first * Basic.conj last).im ^ 2 := powerVariation
      _ ≤ slope * (reading * Norm.Basic.normSq (last - first)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct lineBound slopeNonnegative
      _ ≤ slope * (reading * 10) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct directionBound (Norm.Basic.normSq_nonneg _)) slopeNonnegative
      _ = 10 * slope * reading := by ring1
      _ ≤ 10 * (slope + 1) * reading :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct slopeLe (by decide)) (Norm.Basic.normSq_nonneg _)
  have denominatorPositive : 0 < 40 * (slope + 1) :=
    Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 40) (by decide))
      (Arithmetic.add_pos_of_nonneg_of_pos_direct slopeNonnegative (by decide))
  apply (Field.div_le_iff_pos denominatorPositive).mpr
  calc
    (1 : Fraction.Rational) = (1 / 4 : Fraction.Rational) * 4 := by decide
    _ ≤ (10 * (slope + 1) * reading) * 4 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct quarter (by decide)
    _ = reading * (40 * (slope + 1)) := by ring1

end Purelib.Geometry.Rational.Affine.Segment

end
