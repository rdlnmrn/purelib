module

public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Segment.HalfPlane
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # Real-coordinate bounds on closed affine triangles -/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A common upper bound on three original real coordinates bounds every point of their closed triangle.

Both retained unit affine parameters preserve the bound. Degenerate
triangles, vertex contacts and the three closed sides use the same
two-parameter membership witness.
-/
theorem contains_re_le (first second third candidate : Canonical) (upper : Fraction.Rational)
    (firstBound : first.re ≤ upper) (secondBound : second.re ≤ upper) (thirdBound : third.re ≤ upper)
    (member : Contains first second third candidate) : candidate.re ≤ upper := by
  obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := member
  let lower := min first.re (min second.re third.re)
  have firstBounds : lower ≤ first.re ∧ first.re ≤ upper := ⟨Basic.min_le_left _ _, firstBound⟩
  have secondBounds : lower ≤ second.re ∧ second.re ≤ upper :=
    ⟨Basic.le_trans _ _ _ (Basic.min_le_right _ _) (Basic.min_le_left _ _), secondBound⟩
  have thirdBounds : lower ≤ third.re ∧ third.re ≤ upper :=
    ⟨Basic.le_trans _ _ _ (Basic.min_le_right _ _) (Basic.min_le_right _ _), thirdBound⟩
  have bounded := (Box.coordinate_between firstBounds
    (Box.coordinate_between secondBounds thirdBounds innerUnit) outerUnit).2
  have pointReal : (point first second third outer inner).re =
      first.re + outer * (second.re + inner * (third.re - second.re) - first.re) := by
    simp only [point, line, Basic.add_re, Basic.mul_re, Basic.sub_re, Basic.sub_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have realSame := congrArg (fun value : Canonical => value.re) same
  rewrite [pointReal] at realSame
  rewrite [← realSame]
  exact bounded

/-- A point strictly to the right of all three original vertices lies outside their closed triangle. -/
theorem not_contains_of_re_lt (first second third candidate : Canonical)
    (firstBelow : first.re < candidate.re) (secondBelow : second.re < candidate.re)
    (thirdBelow : third.re < candidate.re) : ¬Contains first second third candidate := by
  intro member
  have upperBelow := Basic.max_lt firstBelow (Basic.max_lt secondBelow thirdBelow)
  have bounded := contains_re_le first second third candidate (max first.re (max second.re third.re))
    (Basic.le_max_left _ _)
    (Basic.le_trans _ _ _ (Basic.le_max_left _ _) (Basic.le_max_right _ _))
    (Basic.le_trans _ _ _ (Basic.le_max_right _ _) (Basic.le_max_right _ _)) member
  exact upperBelow.2 bounded

/-- One positive real projection margin excludes zero from the same filled affine triangle.

The original two unit interpolation clocks retain their complete point
witness. Both affine steps preserve the same fixed scalar projection
margin, so the original point cannot equal zero.
-/
theorem not_contains_zero_of_rotated_real_lower (scalar first second third : Canonical)
    (margin : Fraction.Rational) (positive : 0 < margin)
    (firstLower : margin ≤ (scalar * first).re) (secondLower : margin ≤ (scalar * second).re)
    (thirdLower : margin ≤ (scalar * third).re) : ¬Contains first second third 0 := by
  intro member
  obtain ⟨outer, inner, outerInside, innerInside, same⟩ := member
  have innerBound := Segment.line_rotated_real_lower scalar second third secondLower thirdLower innerInside
  have outerBound := Segment.line_rotated_real_lower scalar first (line second (third - second) inner)
    firstLower innerBound outerInside
  change margin ≤ (scalar * point first second third outer inner).re at outerBound
  have pointRead := congrArg (fun value : Canonical => (scalar * value).re) same
  rewrite [pointRead, Basic.mul_zero, Basic.zero_re] at outerBound
  exact positive.not_ge outerBound

/-- Changing only the third point bounds the squared determinant difference by two original quadrances.

The determinant difference is the coordinate cross product of the original
edge and the displacement between the two queries. Its square is at most
the product of their squared norms, including when either vector is zero.
-/
theorem determinant_difference_sq_le (first second query reference : Canonical) :
    (determinant first second query - determinant first second reference) ^ 2 ≤
      Norm.Basic.normSq (second - first) * Norm.Basic.normSq (query - reference) := by
  have difference : determinant first second query - determinant first second reference =
      (second - first).re * (query - reference).im -
        (second - first).im * (query - reference).re := by
    simp only [-eq_self, -iff_self, determinant, Basic.sub_re, Basic.sub_im]
    ring1
  rewrite [difference]
  exact Bounds.Square.cross_sq_le_product_sums
    (second - first).re (second - first).im (query - reference).re (query - reference).im

/-- A strict rational square bound gives a strict signed upper bound at a nonnegative endpoint. -/
private theorem lt_of_sq_lt_sq {source bound : Fraction.Rational}
    (boundNonnegative : 0 ≤ bound) (squares : source ^ 2 < bound ^ 2) : source < bound := by
  have weak := Arithmetic.le_of_sq_le_sq_direct boundNonnegative squares.1
  refine ⟨weak, ?_⟩
  intro reverse
  have same := Basic.le_antisymm _ _ weak reverse
  apply squares.2
  rewrite [same]
  exact Basic.le_refl _

/-- A paid displacement keeps both signed determinant readings within the same strict margin.

The edge is retained in both readings. A nonnegative scalar margin whose
square strictly exceeds the product of edge and displacement quadrances
bounds the determinant change in both directions, without a square root.
-/
theorem determinant_between_of_normSq_sub_lt (first second query reference : Canonical)
    {margin : Fraction.Rational} (marginNonnegative : 0 ≤ margin)
    (paid : Norm.Basic.normSq (second - first) * Norm.Basic.normSq (query - reference) < margin ^ 2) :
    determinant first second reference - margin < determinant first second query ∧
      determinant first second query < determinant first second reference + margin := by
  have bounded := determinant_difference_sq_le first second query reference
  have squares :
      (determinant first second query - determinant first second reference) ^ 2 < margin ^ 2 :=
    ⟨Basic.le_trans _ _ _ bounded paid.1,
      fun reverse => paid.2 (Basic.le_trans _ _ _ reverse bounded)⟩
  have above := lt_of_sq_lt_sq marginNonnegative squares
  have negativeSquares :
      (-(determinant first second query - determinant first second reference)) ^ 2 < margin ^ 2 := by
    have same : (-(determinant first second query - determinant first second reference)) ^ 2 =
        (determinant first second query - determinant first second reference) ^ 2 := by ring1
    rewrite [same]
    exact squares
  have below := lt_of_sq_lt_sq marginNonnegative negativeSquares
  constructor
  · calc
      determinant first second reference - margin <
          determinant first second reference -
            (-(determinant first second query - determinant first second reference)) :=
        Arithmetic.sub_lt_sub_left_direct below (determinant first second reference)
      _ = determinant first second query := by ring1
  · calc
      determinant first second query =
          (determinant first second query - determinant first second reference) +
            determinant first second reference := by ring1
      _ < margin + determinant first second reference :=
        Arithmetic.add_lt_add_right_direct above (determinant first second reference)
      _ = determinant first second reference + margin := by ring1

/-- A positive scaled determinant margin gives a squared-distance floor from a zero reference.

The retained reference lies on the same original directed line. The
squared cross-product bound applies to its actual query displacement,
including when that reference is the first or second edge endpoint.
-/
theorem normSq_lower_of_scaled_determinant (first second query reference : Canonical)
    {margin scale bound : Fraction.Rational} (marginPositive : 0 < margin)
    (scalePositive : 0 < scale) (boundPositive : 0 < bound)
    (referenceZero : determinant first second reference = 0)
    (edgeBound : Norm.Basic.normSq (second - first) ≤ bound)
    (side : margin ≤ scale * determinant first second query) :
    margin ^ 2 / (scale ^ 2 * bound) ≤ Norm.Basic.normSq (query - reference) := by
  have determinantBound := determinant_difference_sq_le first second query reference
  have zeroReading : (determinant first second query - determinant first second reference) ^ 2 =
      determinant first second query ^ 2 := by
    rewrite [referenceZero]
    ring1
  have originalBound := zeroReading.symm.trans_le determinantBound
  have denominatorPositive : 0 < scale ^ 2 * bound :=
    Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct scalePositive 2) boundPositive
  apply (Field.div_le_iff_pos denominatorPositive).mpr
  calc
    margin ^ 2 ≤ (scale * determinant first second query) ^ 2 :=
      Arithmetic.pow_le_pow_direct marginPositive.le side 2
    _ = scale ^ 2 * determinant first second query ^ 2 := by ring1
    _ ≤ scale ^ 2 * (Norm.Basic.normSq (second - first) * Norm.Basic.normSq (query - reference)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct originalBound (Arithmetic.sq_nonneg_direct scale)
    _ ≤ scale ^ 2 * (bound * Norm.Basic.normSq (query - reference)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct edgeBound (Norm.Basic.normSq_nonneg _))
        (Arithmetic.sq_nonneg_direct scale)
    _ = Norm.Basic.normSq (query - reference) * (scale ^ 2 * bound) := by ring1

/-- A positive determinant difference gives a quadrance floor between the same two queries.

The fixed frame bounds its actual edge quadrance. The reference may have
any directed reading, so the conclusion uses the full determinant gap
rather than requiring the reference to lie on the frame's zero line.
-/
private theorem normSq_lower_of_determinant_difference (first second query reference : Canonical)
    {margin bound : Fraction.Rational} (marginPositive : 0 < margin) (boundPositive : 0 < bound)
    (edgeBound : Norm.Basic.normSq (second - first) ≤ bound)
    (gap : margin ≤ determinant first second query - determinant first second reference) :
    margin ^ 2 / bound ≤ Norm.Basic.normSq (query - reference) := by
  apply (Field.div_le_iff_pos boundPositive).mpr
  calc
    margin ^ 2 ≤ (determinant first second query - determinant first second reference) ^ 2 :=
      Arithmetic.pow_le_pow_direct marginPositive.le gap 2
    _ ≤ Norm.Basic.normSq (second - first) * Norm.Basic.normSq (query - reference) :=
      determinant_difference_sq_le first second query reference
    _ ≤ bound * Norm.Basic.normSq (query - reference) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct edgeBound (Norm.Basic.normSq_nonneg _)
    _ = Norm.Basic.normSq (query - reference) * bound := Fraction.Field.mul_comm _ _

/-- A common positive source-side margin bounds the distance between two closed affine segments.

Both source endpoints have the same positive lower determinant reading,
and both target endpoints are nonpositive in the same fixed frame. The
bound is uniform over the two independent unit segment parameters.
-/
theorem normSq_line_sub_line_lower_of_sides
    (first second sourceInner sourceOuter targetFirst targetLast : Canonical)
    {sourceTime targetTime margin bound : Fraction.Rational}
    (marginPositive : 0 < margin) (boundPositive : 0 < bound)
    (edgeBound : Norm.Basic.normSq (second - first) ≤ bound)
    (sourceInnerSide : margin ≤ determinant first second sourceInner)
    (sourceOuterSide : margin ≤ determinant first second sourceOuter)
    (targetFirstNonpositive : determinant first second targetFirst ≤ 0)
    (targetLastNonpositive : determinant first second targetLast ≤ 0)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (targetUnit : 0 ≤ targetTime ∧ targetTime ≤ 1) :
    margin ^ 2 / bound ≤ Norm.Basic.normSq
      (line sourceInner (sourceOuter - sourceInner) sourceTime -
        line targetFirst (targetLast - targetFirst) targetTime) := by
  let sourceFirst := determinant first second sourceInner
  let sourceLast := determinant first second sourceOuter
  let targetStart := determinant first second targetFirst
  let targetFinish := determinant first second targetLast
  have sourceBounds := Box.coordinate_between
    (show margin ≤ sourceFirst ∧ sourceFirst ≤ max sourceFirst sourceLast from
      ⟨sourceInnerSide, Basic.le_max_left _ _⟩)
    (show margin ≤ sourceLast ∧ sourceLast ≤ max sourceFirst sourceLast from
      ⟨sourceOuterSide, Basic.le_max_right _ _⟩) sourceUnit
  have targetBounds := Box.coordinate_between
    (show min targetStart targetFinish ≤ targetStart ∧ targetStart ≤ 0 from
      ⟨Basic.min_le_left _ _, targetFirstNonpositive⟩)
    (show min targetStart targetFinish ≤ targetFinish ∧ targetFinish ≤ 0 from
      ⟨Basic.min_le_right _ _, targetLastNonpositive⟩) targetUnit
  have sourceSide : margin ≤ determinant first second
      (line sourceInner (sourceOuter - sourceInner) sourceTime) :=
    sourceBounds.1.trans_eq (determinant_line first second sourceInner sourceOuter sourceTime).symm
  have targetSide : determinant first second
      (line targetFirst (targetLast - targetFirst) targetTime) ≤ 0 :=
    (determinant_line first second targetFirst targetLast targetTime).trans_le targetBounds.2
  have gap : margin ≤ determinant first second
        (line sourceInner (sourceOuter - sourceInner) sourceTime) -
      determinant first second (line targetFirst (targetLast - targetFirst) targetTime) :=
    sourceSide.trans ((show determinant first second
        (line sourceInner (sourceOuter - sourceInner) sourceTime) =
      determinant first second (line sourceInner (sourceOuter - sourceInner) sourceTime) - 0 by ring1).trans_le
        (Arithmetic.sub_le_sub_left_direct targetSide _))
  exact normSq_lower_of_determinant_difference first second
    (line sourceInner (sourceOuter - sourceInner) sourceTime)
    (line targetFirst (targetLast - targetFirst) targetTime) marginPositive boundPositive edgeBound gap

end Purelib.Geometry.Rational.Affine.Triangle
