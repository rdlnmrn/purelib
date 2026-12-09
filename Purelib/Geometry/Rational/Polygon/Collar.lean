module

import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Data.Rat.List.Minimum
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-!
# Rational offsets of polygon edges

A clockwise quarter-turn of a common forward direction points into the
right-hand collar. A positive scalar request controls the quadratic term
in the second triangle of each offset quadrilateral.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Collar

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn ofFn_congr)
open Purelib.Geometry.Rational.Affine

/-- Displace an original point along the clockwise quarter-turn of its displayed direction. -/
def point (source direction : Gaussian.Basic.Canonical) (width : Fraction.Rational) :
    Gaussian.Basic.Canonical :=
  ⟨source.re + width * direction.im, source.im - width * direction.re⟩

/-- The original offset reads its two retained coordinates without unfolding its implementation. -/
theorem point_read (source direction : Gaussian.Basic.Canonical) (width : Fraction.Rational) :
    point source direction width =
      ⟨source.re + width * direction.im, source.im - width * direction.re⟩ := by
  apply Gaussian.Basic.ext <;> rfl

/-- The original oriented edge's scalar projection onto the displayed direction. -/
@[expose] def projection (source target direction : Gaussian.Basic.Canonical) : Fraction.Rational :=
  (target.re - source.re) * direction.re + (target.im - source.im) * direction.im

/-- The signed determinant of the two displayed corner directions. -/
private def turn (first last : Gaussian.Basic.Canonical) : Fraction.Rational :=
  first.re * last.im - first.im * last.re

/-- A positive leading coefficient pays a width against either sign of the quadratic coefficient.

The denominator is strictly larger than the absolute correction. The factor
two leaves a strict positive margin even at the requested width.
-/
private def request (leading correction : Fraction.Rational) : Fraction.Rational :=
  leading / (2 * (Fraction.abs correction + 1))

/-- The absolute correction gives a strictly positive request denominator. -/
private theorem denominator_positive (correction : Fraction.Rational) :
    0 < 2 * (Fraction.abs correction + 1) := by
  have oneLe : (1 : Fraction.Rational) ≤ Fraction.abs correction + 1 :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_right_direct (Arithmetic.abs_nonneg_direct correction) 1)
  exact Arithmetic.mul_pos_direct (by decide) ((show (0 : Fraction.Rational) < 1 by decide).trans_le oneLe)

/-- A strictly positive leading coefficient gives a strictly positive offset-width request. -/
private theorem request_positive {leading : Fraction.Rational} (positive : 0 < leading)
    (correction : Fraction.Rational) : 0 < request leading correction :=
  Field.div_pos_direct positive (denominator_positive correction)

/-- Every positive width below the request preserves a strictly positive corrected leading coefficient.

The absolute-value bound controls a negative correction directly. The
strict denominator margin makes the conclusion valid at the weak width bound.
-/
private theorem paid_positive {leading correction width : Fraction.Rational}
    (widthPositive : 0 < width)
    (paid : width ≤ request leading correction) : 0 < leading + width * correction := by
  have denominatorPositive := denominator_positive correction
  have scaled : width * (2 * (Fraction.abs correction + 1)) ≤ leading :=
    (Field.le_div_iff_pos denominatorPositive).mp paid
  have twoLe : (2 : Fraction.Rational) ≤ Fraction.abs correction + 2 :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_right_direct (Arithmetic.abs_nonneg_direct correction) 2)
  have gapPositive : 0 < 2 * (Fraction.abs correction + 1) - Fraction.abs correction :=
    ((show (0 : Fraction.Rational) < 2 by decide).trans_le twoLe).trans_eq (by ring1)
  have small := (Arithmetic.mul_lt_mul_of_pos_left_direct widthPositive
    (Arithmetic.lt_of_sub_pos_direct gapPositive)).trans_le scaled
  have negativeAbs : -Fraction.abs correction ≤ correction :=
    (Arithmetic.neg_le_neg_direct (Basic.le_max_right correction (-correction))).trans_eq (by ring1)
  have lower : -(width * Fraction.abs correction) ≤ width * correction :=
    (show -(width * Fraction.abs correction) = width * (-Fraction.abs correction) by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct negativeAbs widthPositive.le)
  have correctionBound := (Arithmetic.neg_lt_neg_direct small).trans_le lower
  exact (show (0 : Fraction.Rational) = -leading + leading by ring1).trans_lt
    ((Arithmetic.add_lt_add_right_direct correctionBound leading).trans_eq (by ring1))

/-- The width request pays the smaller incident projection against the same retained direction determinant.

Both incident projections must be strictly positive for a positive request.
The single denominator controls the correction at both radial seams and
the second triangle's quadratic area term.
-/
def edgeRequest (source target firstDirection lastDirection : Gaussian.Basic.Canonical) :
    Fraction.Rational :=
  let leading := min (projection source target firstDirection) (projection source target lastDirection)
  let correction := turn firstDirection lastDirection
  request leading correction

/-- Positive incident projections make the original edge's common offset-width request positive. -/
theorem edgeRequest_positive (source target firstDirection lastDirection : Gaussian.Basic.Canonical)
    (firstPositive : 0 < projection source target firstDirection)
    (lastPositive : 0 < projection source target lastDirection) :
    0 < edgeRequest source target firstDirection lastDirection :=
  request_positive (Basic.lt_min firstPositive lastPositive) _

/-- The paid smaller projection controls the correction at both original corners. -/
private theorem corrected_projections_positive (source target firstDirection lastDirection : Gaussian.Basic.Canonical)
    {width : Fraction.Rational} (positive : 0 < width)
    (paid : width ≤ edgeRequest source target firstDirection lastDirection) :
    0 < projection source target firstDirection + width * turn firstDirection lastDirection ∧
      0 < projection source target lastDirection + width * turn firstDirection lastDirection := by
  have small := paid_positive positive paid
  exact ⟨small.trans_le (Arithmetic.add_le_add_right_direct (Basic.min_le_left _ _) _),
    small.trans_le (Arithmetic.add_le_add_right_direct (Basic.min_le_right _ _) _)⟩

/-- A corner and its clockwise offset have zero projection difference along the same normal. -/
theorem radial_projection (source direction : Gaussian.Basic.Canonical) (width : Fraction.Rational) :
    projection source (point source direction width) direction = 0 := by
  dsimp [projection, point]
  ring1

/-- The two displaced neighboring vertices retain strictly positive incident projections.

The same width request controls both radial seams. Each inequality uses the
original edge endpoints and its actual stored corner directions.
-/
theorem offset_projections_positive (source target firstDirection lastDirection : Gaussian.Basic.Canonical)
    {width : Fraction.Rational} (positive : 0 < width)
    (paid : width ≤ edgeRequest source target firstDirection lastDirection) :
    0 < projection source (point target lastDirection width) firstDirection ∧
      0 < projection (point source firstDirection width) target lastDirection := by
  have corrected := corrected_projections_positive source target firstDirection lastDirection positive paid
  constructor
  · exact corrected.1.trans_eq (by dsimp [projection, point, turn]; ring1)
  · exact corrected.2.trans_eq (by dsimp [projection, point, turn]; ring1)

/-- The first offset triangle's signed determinant is its width times the incoming corner projection. -/
private theorem first_determinant (source target direction : Gaussian.Basic.Canonical) (width : Fraction.Rational) :
    (source.re - target.re) * ((point source direction width).im - target.im) -
      (source.im - target.im) * ((point source direction width).re - target.re) =
        width * projection source target direction := by
  dsimp [point, projection]
  ring1

/-- The second offset triangle's signed determinant retains its linear and quadratic width terms. -/
private theorem last_determinant (source target firstDirection lastDirection : Gaussian.Basic.Canonical)
    (width : Fraction.Rational) :
    ((point source firstDirection width).re - target.re) *
        ((point target lastDirection width).im - target.im) -
      ((point source firstDirection width).im - target.im) *
        ((point target lastDirection width).re - target.re) =
      width * (projection source target lastDirection + width * turn firstDirection lastDirection) := by
  dsimp [point, projection, turn]
  ring1

/-- Both triangles of a paid offset edge have strictly positive signed determinants.

The original edge is reversed along the outer boundary. Its two triangles
use the stored source and target offsets in their original ordered positions.
-/
theorem determinants_positive (source target firstDirection lastDirection : Gaussian.Basic.Canonical)
    {width : Fraction.Rational} (positive : 0 < width)
    (firstPositive : 0 < projection source target firstDirection)
    (paid : width ≤ edgeRequest source target firstDirection lastDirection) :
    0 < (source.re - target.re) * ((point source firstDirection width).im - target.im) -
        (source.im - target.im) * ((point source firstDirection width).re - target.re) ∧
      0 < ((point source firstDirection width).re - target.re) *
          ((point target lastDirection width).im - target.im) -
        ((point source firstDirection width).im - target.im) *
          ((point target lastDirection width).re - target.re) := by
  exact ⟨(Arithmetic.mul_pos_direct positive firstPositive).trans_eq
      (first_determinant source target firstDirection width).symm,
    (Arithmetic.mul_pos_direct positive
      (corrected_projections_positive source target firstDirection lastDirection positive paid).2).trans_eq
      (last_determinant source target firstDirection lastDirection width).symm⟩

/-- A point lies strictly on the displayed positive side or on the original closed boundary segment.

When that segment has zero normal projection, this is the convex region
consisting of the open positive half-plane together with the retained
segment. Boundary membership keeps an explicit unit parameter.
-/
@[expose] def VertexSide (first last normal candidate : Gaussian.Basic.Canonical) : Prop :=
  0 < projection first candidate normal ∨
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧ Affine.line first (last - first) time = candidate

/-- Reversing the normal and the directed edge preserves their original scalar projection. -/
theorem projection_reverse_neg (first last normal : Gaussian.Basic.Canonical) :
    projection first last (-normal) = projection last first normal := by
  simp only [projection, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
  ring1

/-- Normal projection is affine along the original segment parameter. -/
theorem projection_line (anchor first last normal : Gaussian.Basic.Canonical) (time : Fraction.Rational) :
    projection anchor (Affine.line first (last - first) time) normal =
      (1 - time) * projection anchor first normal + time * projection anchor last normal := by
  simp only [projection, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
    Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
  ring1

/-- Every point on the original zero-projection segment has that same zero projection. -/
theorem projection_segment_zero (first last normal candidate : Gaussian.Basic.Canonical)
    (onLine : projection first last normal = 0)
    (member : ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
      Affine.line first (last - first) time = candidate) : projection first candidate normal = 0 := by
  obtain ⟨time, _unit, same⟩ := member
  have initial : projection first first normal = 0 := by dsimp [projection]; ring1
  exact (congrArg (fun point => projection first point normal) same).symm.trans
    ((projection_line first first last normal time).trans (by rewrite [initial, onLine]; ring1))

/-- The positive half-plane with its retained boundary segment is closed under unit interpolation.

Two strict readings have a positive common lower bound. A zero endpoint
weight selects the corresponding retained segment point; otherwise a
positive weight preserves the strict side. Two boundary points interpolate
their original unit parameters on that same segment.
-/
private theorem vertexSide_line (first last normal source target : Gaussian.Basic.Canonical)
    (onLine : projection first last normal = 0)
    (sourceSide : VertexSide first last normal source) (targetSide : VertexSide first last normal target)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    VertexSide first last normal (Affine.line source (target - source) time) := by
  have complement := Arithmetic.sub_nonneg_direct unit.2
  have reading := projection_line first source target normal time
  rcases sourceSide with sourcePositive | sourceMember
  · rcases targetSide with targetPositive | targetMember
    · apply Or.inl
      have lower : min (projection first source normal) (projection first target normal) ≤
          (1 - time) * projection first source normal + time * projection first target normal := by
        calc
          _ = (1 - time) * min (projection first source normal) (projection first target normal) +
              time * min (projection first source normal) (projection first target normal) := by ring1
          _ ≤ _ := Arithmetic.add_le_add_direct
            (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) complement)
            (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) unit.1)
      exact ((Basic.lt_min sourcePositive targetPositive).trans_le lower).trans_eq reading.symm
    · by_cases terminal : time = 1
      · subst time
        obtain ⟨parameter, parameterUnit, same⟩ := targetMember
        exact Or.inr ⟨parameter, parameterUnit, same.trans (Affine.line_one source target).symm⟩
      · apply Or.inl
        have below : time < 1 := ⟨unit.2, fun reverse => terminal (Basic.le_antisymm _ _ unit.2 reverse)⟩
        have positive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct below) sourcePositive
        have targetZero := projection_segment_zero first last normal target onLine targetMember
        exact positive.trans_eq ((show (1 - time) * projection first source normal =
          (1 - time) * projection first source normal + time * projection first target normal by
            rewrite [targetZero]; ring1).trans reading.symm)
  · rcases targetSide with targetPositive | targetMember
    · by_cases initial : time = 0
      · subst time
        obtain ⟨parameter, parameterUnit, same⟩ := sourceMember
        exact Or.inr ⟨parameter, parameterUnit, same.trans (Affine.line_zero source (target - source)).symm⟩
      · apply Or.inl
        have timePositive : 0 < time :=
          ⟨unit.1, fun reverse => initial (Basic.le_antisymm _ _ reverse unit.1)⟩
        have positive := Arithmetic.mul_pos_direct timePositive targetPositive
        have sourceZero := projection_segment_zero first last normal source onLine sourceMember
        exact positive.trans_eq ((show time * projection first target normal =
          (1 - time) * projection first source normal + time * projection first target normal by
            rewrite [sourceZero]; ring1).trans reading.symm)
    · obtain ⟨firstTime, firstUnit, firstEq⟩ := sourceMember
      obtain ⟨lastTime, lastUnit, lastEq⟩ := targetMember
      have combinedUnit := Box.coordinate_between firstUnit lastUnit unit
      refine Or.inr ⟨firstTime + time * (lastTime - firstTime), combinedUnit, ?_⟩
      exact (Affine.line_between first last firstTime lastTime time).symm.trans
        (congrArg₂ (fun left right => Affine.line left (right - left) time) firstEq lastEq)

/-- Two unit triangle parameters preserve the same retained half-plane-and-segment region. -/
private theorem vertexSide_triangle (first last normal a b c : Gaussian.Basic.Canonical)
    (onLine : projection first last normal = 0)
    (aSide : VertexSide first last normal a) (bSide : VertexSide first last normal b)
    (cSide : VertexSide first last normal c) {outer inner : Fraction.Rational}
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    VertexSide first last normal (Affine.Triangle.point a b c outer inner) :=
  vertexSide_line first last normal _ _ onLine aSide
    (vertexSide_line first last normal b c onLine bSide cSide innerUnit) outerUnit

/-- Opposite supported triangles meet only on their same original closed boundary segment.

Each of the three vertices lies strictly on its displayed side or on the
retained segment. Two pairs of unit parameters therefore give a shared
segment parameter whenever their actual triangle points coincide.
-/
theorem triangles_meet_on_segment (first last normal a b c d e f : Gaussian.Basic.Canonical)
    (onLine : projection first last normal = 0)
    (aSide : VertexSide first last normal a) (bSide : VertexSide first last normal b)
    (cSide : VertexSide first last normal c) (dSide : VertexSide first last (-normal) d)
    (eSide : VertexSide first last (-normal) e) (fSide : VertexSide first last (-normal) f)
    {firstOuter firstInner lastOuter lastInner : Fraction.Rational}
    (firstOuterUnit : 0 ≤ firstOuter ∧ firstOuter ≤ 1) (firstInnerUnit : 0 ≤ firstInner ∧ firstInner ≤ 1)
    (lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1) (lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1)
    (same : Affine.Triangle.point a b c firstOuter firstInner = Affine.Triangle.point d e f lastOuter lastInner) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
      Affine.line first (last - first) time = Affine.Triangle.point a b c firstOuter firstInner ∧
      Affine.line first (last - first) time = Affine.Triangle.point d e f lastOuter lastInner := by
  have negativeLine : projection first last (-normal) = 0 := by
    simp only [projection, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] at onLine ⊢
    calc
      _ = -((last.re - first.re) * normal.re + (last.im - first.im) * normal.im) := by ring1
      _ = 0 := by rewrite [onLine]; ring1
  have leftSide := vertexSide_triangle first last normal a b c onLine aSide bSide cSide
    firstOuterUnit firstInnerUnit
  have rightSide := vertexSide_triangle first last (-normal) d e f negativeLine dSide eSide fSide
    lastOuterUnit lastInnerUnit
  rcases leftSide with leftPositive | ⟨time, unit, leftEq⟩
  · rcases rightSide with rightPositive | ⟨time, unit, rightEq⟩
    · have reversed := rightPositive.trans_eq
        (congrArg (fun point => projection first point (-normal)) same.symm)
      have opposite : projection first (Affine.Triangle.point a b c firstOuter firstInner) (-normal) =
          -projection first (Affine.Triangle.point a b c firstOuter firstInner) normal := by
        simp only [projection, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
        ring1
      have nonpositive := Arithmetic.neg_le_neg_direct leftPositive.le
      have bound : -projection first (Affine.Triangle.point a b c firstOuter firstInner) normal ≤ 0 :=
        nonpositive.trans_eq (by ring1)
      exact ((reversed.trans_eq opposite).not_ge bound).elim
    · exact ⟨time, unit, rightEq.trans same.symm, rightEq⟩
  · exact ⟨time, unit, leftEq, leftEq.trans same⟩

/-- Two positively oriented triangles sharing a diagonal intersect only on that original closed diagonal.

The clockwise normal to the diagonal gives opposite strict sides for the
two remaining vertices. The common point retains a unit parameter on the
same diagonal, with both original triangle readings preserved.
-/
theorem triangles_meet_on_diagonal (first second third fourth : Gaussian.Basic.Canonical)
    (firstPositive : 0 < (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re))
    (lastPositive : 0 < (third.re - first.re) * (fourth.im - first.im) -
      (third.im - first.im) * (fourth.re - first.re))
    {firstOuter firstInner lastOuter lastInner : Fraction.Rational}
    (firstOuterUnit : 0 ≤ firstOuter ∧ firstOuter ≤ 1) (firstInnerUnit : 0 ≤ firstInner ∧ firstInner ≤ 1)
    (lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1) (lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1)
    (same : Affine.Triangle.point first second third firstOuter firstInner =
      Affine.Triangle.point first third fourth lastOuter lastInner) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
      Affine.line first (third - first) time = Affine.Triangle.point first second third firstOuter firstInner ∧
      Affine.line first (third - first) time = Affine.Triangle.point first third fourth lastOuter lastInner := by
  let normal : Gaussian.Basic.Canonical := ⟨third.im - first.im, -(third.re - first.re)⟩
  have onLine : projection first third normal = 0 := by dsimp [projection, normal]; ring1
  have secondSide : VertexSide first third normal second := Or.inl
    (firstPositive.trans_eq (by dsimp [projection, normal]; ring1))
  have fourthSide : VertexSide first third (-normal) fourth := Or.inl
    (lastPositive.trans_eq (by
      simp only [projection, normal, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
      ring1))
  have sourceSide (direction : Gaussian.Basic.Canonical) : VertexSide first third direction first :=
    Or.inr ⟨0, by decide, Affine.line_zero _ _⟩
  have targetSide (direction : Gaussian.Basic.Canonical) : VertexSide first third direction third :=
    Or.inr ⟨1, by decide, Affine.line_one _ _⟩
  exact triangles_meet_on_segment first third normal first second third first third fourth onLine
    (sourceSide normal) secondSide (targetSide normal) (sourceSide (-normal)) (targetSide (-normal)) fourthSide
    firstOuterUnit firstInnerUnit lastOuterUnit lastInnerUnit same

/-- The squared offset displacement is the original direction quadrance times the squared width. -/
theorem point_normSq_sub (source direction : Gaussian.Basic.Canonical) (width : Fraction.Rational) :
    Gaussian.Norm.Basic.normSq (point source direction width - source) =
      width ^ 2 * Gaussian.Norm.Basic.normSq direction := by
  simp only [point, Gaussian.Norm.Basic.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
  ring1

/-- Compute a positive width allowance paying a requested squared offset error.

The same original direction supplies its quadrance once. The initial cap
one bounds the squared width by the width, so this rational request avoids
any square-root construction.
-/
def displacementRequest (direction : Gaussian.Basic.Canonical) (target : Fraction.Rational) : Fraction.Rational :=
  min 1 (target / (Gaussian.Norm.Basic.normSq direction + 1))

/-- Every positive squared-error target gives a positive offset-width request. -/
theorem displacementRequest_positive (direction : Gaussian.Basic.Canonical) {target : Fraction.Rational}
    (positive : 0 < target) : 0 < displacementRequest direction target := by
  exact Basic.lt_min (by decide) (Field.div_pos_direct positive
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Gaussian.Norm.Basic.normSq_nonneg direction) (by decide)))

/-- A paid positive width keeps the complete original offset below its requested squared displacement.

The original request bounds both the width and its direction-weighted
linear error. The squared width is no larger, and the denominator's extra
one retains a strict inequality even for a zero direction.
-/
theorem point_close (source direction : Gaussian.Basic.Canonical) {width target : Fraction.Rational}
    (positive : 0 < width) (paid : width ≤ displacementRequest direction target) :
    Gaussian.Norm.Basic.normSq (point source direction width - source) < target := by
  let quadrance := Gaussian.Norm.Basic.normSq direction
  have denominatorPositive : 0 < quadrance + 1 :=
    (show (0 : Fraction.Rational) < 1 by decide).trans_le
      ((Fraction.Field.zero_add 1).symm.trans_le
        (Arithmetic.add_le_add_right_direct (Gaussian.Norm.Basic.normSq_nonneg direction) 1))
  have widthSmall : width ≤ 1 := paid.trans (Basic.min_le_left _ _)
  have weighted : width * (quadrance + 1) ≤ target :=
    (Field.le_div_iff_pos denominatorPositive).mp (paid.trans (Basic.min_le_right _ _))
  rewrite [point_normSq_sub, pow_two]
  calc
    width * width * quadrance ≤ width * quadrance :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct widthSmall positive.le)
        (Gaussian.Norm.Basic.normSq_nonneg direction)).trans_eq (by ring1)
    _ < width * (quadrance + 1) :=
      Arithmetic.mul_lt_mul_of_pos_left_direct positive
        ((show quadrance = quadrance + 0 by ring1).trans_lt
          (Arithmetic.add_lt_add_left_direct (by decide : (0 : Fraction.Rational) < 1) quadrance))
    _ ≤ target := weighted

/-- The original request reads its retained direction quadrance and the same unit cap. -/
theorem displacementRequest_read (direction : Gaussian.Basic.Canonical) (target : Fraction.Rational) :
    displacementRequest direction target = min 1 (target / (Gaussian.Norm.Basic.normSq direction + 1)) := by
  unfold displacementRequest
  exact congrArg (min (1 : Fraction.Rational)) (Eq.refl _)

/-- Reversing the retained direction keeps the same squared-displacement width request. -/
theorem displacementRequest_neg (direction : Gaussian.Basic.Canonical) (target : Fraction.Rational) :
    displacementRequest (-direction) target = displacementRequest direction target := by
  unfold displacementRequest
  rewrite [Gaussian.Norm.Basic.normSq_neg]
  rfl

/-- Symmetric corner queries with strict opposite readings on both original incident edges.

The pair is centered on the original shared vertex. Both left readings are
positive and both right readings are negative; both squared displacements
pay the same allowance. These vertex queries retain two incident edges,
whereas an interior-edge crossing retains one strict segment parameter.
-/
abbrev CornerQueries (first middle last : Gaussian.Basic.Canonical) (allowance : Fraction.Rational) :=
  {queries : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical //
    queries.1 + queries.2 = middle + middle ∧
    0 < (middle - first).re * (queries.2 - first).im - (middle - first).im * (queries.2 - first).re ∧
    0 < (last - middle).re * (queries.2 - middle).im - (last - middle).im * (queries.2 - middle).re ∧
    (middle - first).re * (queries.1 - first).im - (middle - first).im * (queries.1 - first).re < 0 ∧
    (last - middle).re * (queries.1 - middle).im - (last - middle).im * (queries.1 - middle).re < 0 ∧
    Gaussian.Norm.Basic.normSq (queries.1 - middle) < allowance ∧
    Gaussian.Norm.Basic.normSq (queries.2 - middle) < allowance}

/-- Clockwise and counterclockwise offsets read the same two original incident projections with opposite signs. -/
private theorem corner_point_readings (first middle last direction : Gaussian.Basic.Canonical)
    (width : Fraction.Rational) :
    (middle - first).re * (point middle direction width - first).im -
        (middle - first).im * (point middle direction width - first).re =
      -(width * projection first middle direction) ∧
    (last - middle).re * (point middle direction width - middle).im -
        (last - middle).im * (point middle direction width - middle).re =
      -(width * projection middle last direction) ∧
    (middle - first).re * (point middle (-direction) width - first).im -
        (middle - first).im * (point middle (-direction) width - first).re =
      width * projection first middle direction ∧
    (last - middle).re * (point middle (-direction) width - middle).im -
        (last - middle).im * (point middle (-direction) width - middle).re =
      width * projection middle last direction := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [-eq_self, -iff_self, point, projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1

/-- Construct paid corner queries from the retained common forward direction and original shared vertex.

One original displacement request supplies one width. The two original
point operations consume that width and opposite views of the same stored
direction, keeping the original three endpoints and both incident signs.
-/
def cornerQueries {first middle last : Gaussian.Basic.Canonical}
    (direction : Segment.ForwardDirection first middle last) (allowance : Fraction.Rational)
    (positive : 0 < allowance) : CornerQueries first middle last allowance := by
  let width := displacementRequest direction.val allowance
  let right := point middle direction.val width
  let left := point middle (-direction.val) width
  have widthPositive : 0 < width := displacementRequest_positive direction.val positive
  have firstPositive : 0 < projection first middle direction.val := by
    simpa only [projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] using direction.property.1
  have lastPositive : 0 < projection middle last direction.val := by
    simpa only [projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] using direction.property.2
  have firstProduct := Arithmetic.mul_pos_direct widthPositive firstPositive
  have lastProduct := Arithmetic.mul_pos_direct widthPositive lastPositive
  have firstNegative : -(width * projection first middle direction.val) < 0 :=
    (Arithmetic.neg_lt_neg_direct firstProduct).trans_eq (by ring1)
  have lastNegative : -(width * projection middle last direction.val) < 0 :=
    (Arithmetic.neg_lt_neg_direct lastProduct).trans_eq (by ring1)
  have readings := corner_point_readings first middle last direction.val width
  have centered : right + left = middle + middle := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, right, left, point, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
  have leftPaid : width ≤ displacementRequest (-direction.val) allowance := by
    rewrite [displacementRequest_neg]
    exact Basic.le_refl _
  exact ⟨(right, left), centered, firstProduct.trans_eq readings.2.2.1.symm,
    lastProduct.trans_eq readings.2.2.2.symm, readings.1.trans_lt firstNegative,
    readings.2.1.trans_lt lastNegative,
    point_close middle direction.val widthPositive (Basic.le_refl _),
    point_close middle (-direction.val) widthPositive leftPaid⟩

/-- The corner query pair retains the exact original offset operations and one common displacement request.

This complete-value readback exposes both query values while their
orientation and distance certificates remain opaque.
-/
theorem cornerQueries_read {first middle last : Gaussian.Basic.Canonical}
    (direction : Segment.ForwardDirection first middle last) (allowance : Fraction.Rational)
    (positive : 0 < allowance) :
    let width := displacementRequest direction.val allowance
    (cornerQueries direction allowance positive).val =
      (point middle direction.val width, point middle (-direction.val) width) := by
  unfold cornerQueries
  exact Prod.ext rfl rfl

/-- Negating the correction preserves the original absolute-value width request. -/
private theorem request_neg (leading correction : Fraction.Rational) :
    request leading (-correction) = request leading correction := by
  unfold request Fraction.abs
  rewrite [(by ring1 : -(-correction) = correction), Basic.max_comm (-correction) correction]
  rfl

/-- The original edge request reads both projections and its absolute direction determinant. -/
theorem edgeRequest_read (source target firstDirection lastDirection : Canonical) :
    edgeRequest source target firstDirection lastDirection =
      min (projection source target firstDirection) (projection source target lastDirection) /
        (2 * (Fraction.abs (firstDirection.re * lastDirection.im - firstDirection.im * lastDirection.re) + 1)) := by
  unfold edgeRequest request turn
  exact congrArg (fun leading : Fraction.Rational => leading /
    (2 * (Fraction.abs (firstDirection.re * lastDirection.im - firstDirection.im * lastDirection.re) + 1)))
    (Eq.refl _)

/-- Reversing the original edge and both retained corner directions preserves its paid width request.

The incident projections exchange places. Their minimum is unchanged,
and the direction determinant reverses sign inside the same absolute value.
-/
theorem edgeRequest_reverse_neg (source target firstDirection lastDirection : Canonical) :
    edgeRequest target source (-lastDirection) (-firstDirection) =
      edgeRequest source target firstDirection lastDirection := by
  unfold edgeRequest
  rewrite [projection_reverse_neg, projection_reverse_neg]
  have leading : min (projection source target lastDirection) (projection source target firstDirection) =
      min (projection source target firstDirection) (projection source target lastDirection) :=
    Basic.le_antisymm _ _
      (Basic.le_min (Basic.min_le_right _ _) (Basic.min_le_left _ _))
      (Basic.le_min (Basic.min_le_right _ _) (Basic.min_le_left _ _))
  have correction : turn (-lastDirection) (-firstDirection) = -turn firstDirection lastDirection := by
    simp only [turn, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
    ring1
  rewrite [leading, correction, request_neg]
  rfl

/-- The same paid width controls both original endpoint projections for the left offset chord.

Reverse the edge and both stored directions, apply the original clockwise
projection law, and read the two original projections in their forward order.
-/
theorem offset_projections_positive_left (source target firstDirection lastDirection : Canonical)
    {width : Fraction.Rational} (positive : 0 < width)
    (paid : width ≤ edgeRequest source target firstDirection lastDirection) :
    0 < projection source (point target (-lastDirection) width) firstDirection ∧
      0 < projection (point source (-firstDirection) width) target lastDirection := by
  have reversedPaid := paid.trans_eq (edgeRequest_reverse_neg source target firstDirection lastDirection).symm
  have reversed := offset_projections_positive target source (-lastDirection) (-firstDirection) positive reversedPaid
  exact ⟨reversed.2.trans_eq (projection_reverse_neg _ _ _),
    reversed.1.trans_eq (projection_reverse_neg _ _ _)⟩

/-- A left offset has zero projection along the same original unnegated direction. -/
theorem radial_projection_left (source direction : Canonical) (width : Fraction.Rational) :
    projection source (point source (-direction) width) direction = 0 := by
  simp only [projection, point, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
  ring1

/-- An incoming line ray has nonpositive forward projection relative to its original endpoint. -/
private theorem incoming_projection_nonpos (previous source normal : Canonical)
    (forward : 0 < projection previous source normal) {time : Fraction.Rational} (before : time ≤ 1) :
    projection source (Affine.line previous (source - previous) time) normal ≤ 0 := by
  have complement := Arithmetic.sub_nonneg_direct before
  have product := Arithmetic.mul_nonneg_direct complement forward.le
  have upper : -((1 - time) * projection previous source normal) ≤ 0 :=
    (Arithmetic.neg_le_neg_direct product).trans_eq (by ring1)
  have reading : projection source (Affine.line previous (source - previous) time) normal =
      -((1 - time) * projection previous source normal) := by
    simp only [projection, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  exact reading.trans_le upper

/-- A nonzero original side reading excludes a point from every parameter of its supporting line. -/
private theorem line_ne_point_of_nonzero_side {first second candidate : Canonical}
    (nonzero : Triangle.determinant first second candidate ≠ 0) (time : Fraction.Rational) :
    Affine.line first (second - first) time ≠ candidate := by
  intro same
  apply nonzero
  have zero : Triangle.determinant first second (Affine.line first (second - first) time) = 0 := by
    simp only [-eq_self, -iff_self, Triangle.determinant, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  exact (congrArg (Triangle.determinant first second) same).symm.trans zero

/-- A chord leaving an incoming endpoint into its forward half-plane misses the original incoming closed edge.

The first query itself is apart from the incoming line. Every other unit
query parameter has strictly positive forward projection, whereas the
whole original incoming edge has nonpositive forward projection.
-/
private theorem chord_disjoint_incoming (previous source first last normal : Canonical)
    (forward : 0 < projection previous source normal)
    (firstZero : projection source first normal = 0)
    (lastPositive : 0 < projection source last normal)
    (firstApart : ∀ time : Fraction.Rational, Affine.line previous (source - previous) time ≠ first)
    (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    Affine.line previous (source - previous) sourceTime ≠ Affine.line first (last - first) queryTime := by
  intro same
  by_cases atStart : queryTime = 0
  · rewrite [atStart, Affine.line_zero] at same
    exact firstApart sourceTime same
  · have queryPositive : 0 < queryTime := by
      exact ⟨queryUnit.1, fun reverse => atStart (Basic.le_antisymm _ _ reverse queryUnit.1)⟩
    have reading : projection source (Affine.line first (last - first) queryTime) normal =
        queryTime * projection source last normal := by
      rewrite [projection_line, firstZero]
      ring1
    have above := (Arithmetic.mul_pos_direct queryPositive lastPositive).trans_eq reading.symm
    have below := incoming_projection_nonpos previous source normal forward sourceUnit.2
    have sameReading := congrArg (fun value => projection source value normal) same
    exact above.not_ge (sameReading.symm.trans_le below)

/-- Reversing both original segments transfers incoming chord clearance to the outgoing endpoint.

The same retained forward normal is negated. Both original unit parameters
are complemented, so the endpoint and half-plane argument is reused without
changing either closed segment or its query chord.
-/
private theorem chord_disjoint_outgoing (target next first last normal : Canonical)
    (forward : 0 < projection target next normal)
    (lastZero : projection target last normal = 0)
    (firstPositive : 0 < projection first target normal)
    (lastApart : ∀ time : Fraction.Rational, Affine.line target (next - target) time ≠ last)
    (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    Affine.line target (next - target) sourceTime ≠ Affine.line first (last - first) queryTime := by
  have reversedForward := forward.trans_eq (projection_reverse_neg next target normal).symm
  have reversedZero : projection target last (-normal) = 0 := by
    calc
      _ = -projection target last normal := by
        simp only [projection, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
        ring1
      _ = 0 := by rewrite [lastZero]; ring1
  have reversedPositive := firstPositive.trans_eq (projection_reverse_neg target first normal).symm
  have reversedApart (time : Fraction.Rational) : Affine.line next (target - next) time ≠ last := by
    intro same
    exact lastApart (1 - time) ((Segment.line_reverse next target time).trans same)
  have sourceComplement : 0 ≤ 1 - sourceTime ∧ 1 - sourceTime ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct sourceUnit.2,
      (Arithmetic.sub_le_sub_left_direct sourceUnit.1 1).trans_eq (by ring1)⟩
  have queryComplement : 0 ≤ 1 - queryTime ∧ 1 - queryTime ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct queryUnit.2,
      (Arithmetic.sub_le_sub_left_direct queryUnit.1 1).trans_eq (by ring1)⟩
  have excluded := chord_disjoint_incoming next target last first (-normal) reversedForward reversedZero
    reversedPositive reversedApart (1 - sourceTime) (1 - queryTime) sourceComplement queryComplement
  intro same
  exact excluded ((Segment.line_reverse target next sourceTime).trans
    (same.trans (Segment.line_reverse first last queryTime).symm))

/-- Both paid offset chords miss the two original closed neighboring edges.

The retained common directions belong to the same four successive points.
The original width request keeps each chord strictly forward at its source
and strictly backward at its target. Its own endpoint offsets have nonzero
incident side readings. All original source and query unit parameters remain
explicit, for either corner orientation and either side of the central edge.
-/
theorem offset_chord_disjoint_neighbors {previous source target next : Canonical}
    (firstDirection : Segment.ForwardDirection previous source target)
    (lastDirection : Segment.ForwardDirection source target next)
    {width : Fraction.Rational} (positive : 0 < width)
    (paid : width ≤ edgeRequest source target firstDirection.val lastDirection.val)
    (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    let firstRight := point source firstDirection.val width
    let lastRight := point target lastDirection.val width
    let firstLeft := point source (-firstDirection.val) width
    let lastLeft := point target (-lastDirection.val) width
    (Affine.line previous (source - previous) sourceTime ≠
      Affine.line firstRight (lastRight - firstRight) queryTime) ∧
    (Affine.line target (next - target) sourceTime ≠
      Affine.line firstRight (lastRight - firstRight) queryTime) ∧
    (Affine.line previous (source - previous) sourceTime ≠
      Affine.line firstLeft (lastLeft - firstLeft) queryTime) ∧
    (Affine.line target (next - target) sourceTime ≠
      Affine.line firstLeft (lastLeft - firstLeft) queryTime) := by
  have firstPositive : 0 < projection previous source firstDirection.val := by
    simpa only [projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] using firstDirection.property.1
  have lastPositive : 0 < projection target next lastDirection.val := by
    simpa only [projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] using lastDirection.property.2
  have firstProduct := Arithmetic.mul_pos_direct positive firstPositive
  have lastProduct := Arithmetic.mul_pos_direct positive lastPositive
  have firstNegative : -(width * projection previous source firstDirection.val) < 0 :=
    (Arithmetic.neg_lt_neg_direct firstProduct).trans_eq (by ring1)
  have lastNegative : -(width * projection target next lastDirection.val) < 0 :=
    (Arithmetic.neg_lt_neg_direct lastProduct).trans_eq (by ring1)
  have firstReadings := corner_point_readings previous source target firstDirection.val width
  have lastReadings := corner_point_readings source target next lastDirection.val width
  have firstRightSide : Triangle.determinant previous source (point source firstDirection.val width) =
      -(width * projection previous source firstDirection.val) := firstReadings.1
  have lastRightSide : Triangle.determinant target next (point target lastDirection.val width) =
      -(width * projection target next lastDirection.val) := lastReadings.2.1
  have firstLeftSide : Triangle.determinant previous source (point source (-firstDirection.val) width) =
      width * projection previous source firstDirection.val := firstReadings.2.2.1
  have lastLeftSide : Triangle.determinant target next (point target (-lastDirection.val) width) =
      width * projection target next lastDirection.val := lastReadings.2.2.2
  have firstRightApart := line_ne_point_of_nonzero_side (firstRightSide.trans_lt firstNegative).ne
  have lastRightApart := line_ne_point_of_nonzero_side (lastRightSide.trans_lt lastNegative).ne
  have firstLeftApart := line_ne_point_of_nonzero_side (firstProduct.trans_eq firstLeftSide.symm).ne'
  have lastLeftApart := line_ne_point_of_nonzero_side (lastProduct.trans_eq lastLeftSide.symm).ne'
  have rightReadings := offset_projections_positive source target firstDirection.val lastDirection.val positive paid
  have leftReadings := offset_projections_positive_left source target firstDirection.val lastDirection.val positive paid
  exact ⟨chord_disjoint_incoming _ _ _ _ _ firstPositive (radial_projection _ _ _) rightReadings.1
      firstRightApart sourceTime queryTime sourceUnit queryUnit,
    chord_disjoint_outgoing _ _ _ _ _ lastPositive (radial_projection _ _ _) rightReadings.2
      lastRightApart sourceTime queryTime sourceUnit queryUnit,
    chord_disjoint_incoming _ _ _ _ _ firstPositive (radial_projection_left _ _ _) leftReadings.1
      firstLeftApart sourceTime queryTime sourceUnit queryUnit,
    chord_disjoint_outgoing _ _ _ _ _ lastPositive (radial_projection_left _ _ _) leftReadings.2
      lastLeftApart sourceTime queryTime sourceUnit queryUnit⟩

/-- Compute one width paying every retained vertex displacement and every original cyclic edge request.

Each ordered entry reads the original point and direction at its bounded
index and successor once. Its two requests share those readings, and one
finite minimum pays both requirements throughout the same boundary.
-/
def widthRequest {count : Nat} (positive : 0 < count) (coordinates directions : Fin count → Canonical)
    (allowance : Fraction.Rational) : Fraction.Rational :=
  positiveMinimum (List.ofFn fun index : Fin count =>
    let next := Successor.cyclicSuccessor positive index
    let firstDirection := directions index
    let lastDirection := directions next
    let source := coordinates index
    let target := coordinates next
    min (displacementRequest firstDirection allowance) (edgeRequest source target firstDirection lastDirection))

/-- The common width reads the exact ordered original minimum of its two retained requests per vertex. -/
theorem widthRequest_read {count : Nat} (positive : 0 < count) (coordinates directions : Fin count → Canonical)
    (allowance : Fraction.Rational) : widthRequest positive coordinates directions allowance =
      positiveMinimum (List.ofFn fun index : Fin count =>
        min (displacementRequest (directions index) allowance)
          (edgeRequest (coordinates index) (coordinates (Successor.cyclicSuccessor positive index))
            (directions index) (directions (Successor.cyclicSuccessor positive index)))) := by
  unfold widthRequest
  apply congrArg positiveMinimum
  apply ofFn_congr
  intro index
  rfl

/-- Positive displacement allowance and both original edge projections give a positive common width.

Every retained vertex request and edge request is positive. Their ordered
minimum therefore gives a positive width without a further search or
caller-supplied numerical width.
-/
theorem widthRequest_positive {count : Nat} (positive : 0 < count) (coordinates directions : Fin count → Canonical)
    {allowance : Fraction.Rational} (allowancePositive : 0 < allowance)
    (forward : ∀ index : Fin count,
      0 < projection (coordinates index) (coordinates (Successor.cyclicSuccessor positive index)) (directions index) ∧
      0 < projection (coordinates index) (coordinates (Successor.cyclicSuccessor positive index))
        (directions (Successor.cyclicSuccessor positive index))) :
    0 < widthRequest positive coordinates directions allowance := by
  rewrite [widthRequest_read]
  apply positiveMinimum_pos
  intro value member
  obtain ⟨index, same⟩ := mem_ofFn.mp member
  exact (Basic.lt_min (displacementRequest_positive (directions index) allowancePositive)
    (edgeRequest_positive _ _ _ _ (forward index).1 (forward index).2)).trans_eq same

/-- The same computed width pays each retained original vertex displacement request. -/
theorem widthRequest_le_displacement {count : Nat} (positive : 0 < count)
    (coordinates directions : Fin count → Canonical) (allowance : Fraction.Rational) (index : Fin count) :
    widthRequest positive coordinates directions allowance ≤ displacementRequest (directions index) allowance := by
  rewrite [widthRequest_read]
  exact (positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨index, rfl⟩)).trans (Basic.min_le_left _ _)

/-- The same computed width pays each original edge request on its retained cyclic successor. -/
theorem widthRequest_le_edge {count : Nat} (positive : 0 < count)
    (coordinates directions : Fin count → Canonical) (allowance : Fraction.Rational) (index : Fin count) :
    widthRequest positive coordinates directions allowance ≤
      edgeRequest (coordinates index) (coordinates (Successor.cyclicSuccessor positive index))
        (directions index) (directions (Successor.cyclicSuccessor positive index)) := by
  rewrite [widthRequest_read]
  exact (positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨index, rfl⟩)).trans (Basic.min_le_right _ _)

/-- Both positively projected offset chords miss their own original supporting line at every source parameter.

Both right endpoint readings are strictly negative; both left readings are
strictly positive. The original same-side interpolation law excludes the
whole query chord from the original central edge and its supporting line.
-/
theorem offset_chord_disjoint_source (source target firstDirection lastDirection : Canonical)
    {width : Fraction.Rational} (positive : 0 < width)
    (firstForward : 0 < projection source target firstDirection)
    (lastForward : 0 < projection source target lastDirection)
    (sourceTime queryTime : Fraction.Rational) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    (Affine.line source (target - source) sourceTime ≠
      Affine.line (point source firstDirection width)
        (point target lastDirection width - point source firstDirection width) queryTime) ∧
    (Affine.line source (target - source) sourceTime ≠
      Affine.line (point source (-firstDirection) width)
        (point target (-lastDirection) width - point source (-firstDirection) width) queryTime) := by
  have firstReadings := corner_point_readings source source target firstDirection width
  have lastReadings := corner_point_readings source target target lastDirection width
  have firstRight : Triangle.determinant source target (point source firstDirection width) =
      -(width * projection source target firstDirection) := firstReadings.2.1
  have lastRight : Triangle.determinant source target (point target lastDirection width) =
      -(width * projection source target lastDirection) := lastReadings.1
  have firstLeft : Triangle.determinant source target (point source (-firstDirection) width) =
      width * projection source target firstDirection := firstReadings.2.2.2
  have lastLeft : Triangle.determinant source target (point target (-lastDirection) width) =
      width * projection source target lastDirection := lastReadings.2.2.1
  have firstProduct := Arithmetic.mul_pos_direct positive firstForward
  have lastProduct := Arithmetic.mul_pos_direct positive lastForward
  have firstNegative : -(width * projection source target firstDirection) < 0 :=
    (Arithmetic.neg_lt_neg_direct firstProduct).trans_eq (by ring1)
  have lastNegative : -(width * projection source target lastDirection) < 0 :=
    (Arithmetic.neg_lt_neg_direct lastProduct).trans_eq (by ring1)
  exact ⟨(show Triangle.SameSide source target (point source firstDirection width)
      (point target lastDirection width) from
      .inr ⟨firstRight.trans_lt firstNegative, lastRight.trans_lt lastNegative⟩).disjoint
      sourceTime queryTime queryUnit,
    (show Triangle.SameSide source target (point source (-firstDirection) width)
      (point target (-lastDirection) width) from
      .inl ⟨firstProduct.trans_eq firstLeft.symm, lastProduct.trans_eq lastLeft.symm⟩).disjoint
      sourceTime queryTime queryUnit⟩

end Purelib.Geometry.Rational.Polygon.Collar
