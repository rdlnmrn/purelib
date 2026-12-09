module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Continuation
import Purelib.Geometry.Rational.Affine
-- The actual first-positive polygon shape reduces the retained affine Cut projections.
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Edge subdivision under actual grid cuts

The contained-cut case retains the original ordered axis cuts and their fan
occurrences, including boundaries and degenerate triangles.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The continued reading of a triangle vanishes when its signed area vanishes. -/
theorem continuationReading_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangle : CoordinateTriangle)
    (zero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    continuationReading steps triangle = 0 := by
  apply continueCuts_zero_area
  intro item member
  cases member with
  | head => exact zero
  | tail _ impossible => nomatch impossible

/-- Subdivision at the initial endpoint is valid through arbitrary actual cuts. -/
theorem continuationReading_subdivide_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical) :
    continuationReading steps ⟨a, b, c⟩ =
      continuationReading steps ⟨a, Affine.line a (b - a) 0, c⟩ +
        continuationReading steps ⟨Affine.line a (b - a) 0, b, c⟩ := by
  rw [Affine.line_zero]
  have zero : continuationReading steps ⟨a, a, c⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [zero]
  ring1

/-- Subdivision at the final endpoint is valid through arbitrary actual cuts. -/
theorem continuationReading_subdivide_one (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical) :
    continuationReading steps ⟨a, b, c⟩ =
      continuationReading steps ⟨a, Affine.line a (b - a) 1, c⟩ +
        continuationReading steps ⟨Affine.line a (b - a) 1, b, c⟩ := by
  rw [Affine.line_one]
  have zero : continuationReading steps ⟨b, b, c⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [zero]
  ring1

/-- A continued reading is unchanged when each actual cut contains the input. -/
theorem continuationReading_contained (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangle : CoordinateTriangle)
    (inside : ∀ step ∈ steps, AffineCut.InHalf step.2.2
      (ClippedTriangle.lineStart step.1 step.2.1)
      (ClippedTriangle.lineEnd step.1 step.2.1) triangle) :
    continuationReading steps triangle = continuationReading [] triangle := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      have current : AffineCut.InHalf side (ClippedTriangle.lineStart axis cut)
          (ClippedTriangle.lineEnd axis cut) triangle := inside _ (List.Mem.head rest)
      have tail : ∀ step ∈ rest, AffineCut.InHalf step.2.2
          (ClippedTriangle.lineStart step.1 step.2.1)
          (ClippedTriangle.lineEnd step.1 step.2.1) triangle := by
        intro step member
        exact inside step (List.Mem.tail _ member)
      change CoordinateFan.areaSum (continueCuts ((axis, cut, side) :: rest) [triangle]) = _
      rw [continueCuts_inside rest axis cut side [triangle] (by
        intro item member
        cases member with
        | head => exact current
        | tail _ impossible => nomatch impossible)]
      exact ih tail

/-- A point of a closed affine segment retains the endpoints' half-plane bound. -/
private theorem segment_in_half (side : Bool) (first last a b : Canonical) (time : Rational)
    (ha : 0 ≤ AffineCut.reading side first last a)
    (hb : 0 ≤ AffineCut.reading side first last b)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ AffineCut.reading side first last (Affine.line a (b - a) time) := by
  rw [AffineCut.reading_affine]
  have remaining := Arithmetic.sub_nonneg_direct upper
  have sum := Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct remaining ha)
    (Arithmetic.mul_nonneg_direct lower hb)
  have zero : (0 : Rational) + 0 = 0 := by ring1
  rw [zero] at sum
  have equal : AffineCut.reading side first last a + time *
      (AffineCut.reading side first last b - AffineCut.reading side first last a) =
      (1 - time) * AffineCut.reading side first last a +
        time * AffineCut.reading side first last b := by ring1
  rw [equal]
  exact sum

/-- Subdividing an edge preserves its actual continued reading when every cut contains the triangle.

Every original cut is executed independently on the original triangle and each
child. Convexity supplies the intermediate point's bound, including endpoints
and cut boundaries; no equality of the generated caches is assumed.
-/
theorem continuationReading_subdivide_contained
    (steps : List (ClippedTriangle.Axis × Rational × Bool)) (a b c : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (inside : ∀ step ∈ steps, AffineCut.InHalf step.2.2
      (ClippedTriangle.lineStart step.1 step.2.1)
      (ClippedTriangle.lineEnd step.1 step.2.1) ⟨a, b, c⟩) :
    continuationReading steps ⟨a, b, c⟩ =
      continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩ := by
  have firstInside : ∀ step ∈ steps, AffineCut.InHalf step.2.2
      (ClippedTriangle.lineStart step.1 step.2.1)
      (ClippedTriangle.lineEnd step.1 step.2.1) ⟨a, Affine.line a (b - a) time, c⟩ := by
    intro step member
    have bounds := inside step member
    exact ⟨bounds.1, segment_in_half _ _ _ _ _ _ bounds.1 bounds.2.1 lower upper, bounds.2.2⟩
  have secondInside : ∀ step ∈ steps, AffineCut.InHalf step.2.2
      (ClippedTriangle.lineStart step.1 step.2.1)
      (ClippedTriangle.lineEnd step.1 step.2.1) ⟨Affine.line a (b - a) time, b, c⟩ := by
    intro step member
    have bounds := inside step member
    exact ⟨segment_in_half _ _ _ _ _ _ bounds.1 bounds.2.1 lower upper, bounds.2.1, bounds.2.2⟩
  rw [continuationReading_contained steps _ inside,
    continuationReading_contained steps _ firstInside,
    continuationReading_contained steps _ secondInside]
  exact continuationReading_subdivide_empty a b c time

/-- A cut that excludes a triangle also excludes both affine edge children.

The subsequent cuts are the actual continuation on each independently cut
occurrence. Boundary points and coincident vertices are retained.
-/
theorem continuationReading_subdivide_opposite
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool)
    (a b c : Canonical) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (outside : AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨a, b, c⟩) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  have middle := segment_in_half (!side) _ _ _ _ _ outside.1 outside.2.1 lower upper
  have first : AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨a, Affine.line a (b - a) time, c⟩ :=
    ⟨outside.1, middle, outside.2.2⟩
  have second : AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨Affine.line a (b - a) time, b, c⟩ :=
    ⟨middle, outside.2.1, outside.2.2⟩
  have vanishes (triangle : CoordinateTriangle)
      (h : AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut)
        (ClippedTriangle.lineEnd axis cut) triangle) :
      continuationReading ((axis, cut, side) :: steps) triangle = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head => exact h
    | tail _ impossible => nomatch impossible
  rw [vanishes _ outside, vanishes _ first, vanishes _ second]
  ring1

/-- A shared affine diagonal point turns four continued edge splits into a diagonal flip.

The supplied subdivision law is for the same actual suffix on every occurrence.
Both diagonal parameters are retained with their bounds and their common point;
cyclic rotation and four applications of that law give the two ordered fans.
-/
theorem continuationReading_diagonal_flip_of_subdivision
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (a b c d : Canonical) (firstTime secondTime : Rational)
    (firstLower : 0 ≤ firstTime) (firstUpper : firstTime ≤ 1)
    (secondLower : 0 ≤ secondTime) (secondUpper : secondTime ≤ 1)
    (intersection : Affine.line a (c - a) firstTime = Affine.line b (d - b) secondTime) :
    continuationReading steps ⟨a, b, c⟩ + continuationReading steps ⟨a, c, d⟩ =
      continuationReading steps ⟨a, b, d⟩ + continuationReading steps ⟨b, c, d⟩ := by
  let p := Affine.line a (c - a) firstTime
  have reversePoint : p = Affine.line c (a - c) (1 - firstTime) := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - firstTime) = firstTime := by ring1
    rw [double]
  have secondPoint : p = Affine.line b (d - b) secondTime := intersection
  have reverseLower : 0 ≤ 1 - firstTime := Arithmetic.sub_nonneg_direct firstUpper
  have reverseUpper : 1 - firstTime ≤ 1 := by
    exact (Arithmetic.sub_le_sub_left_direct firstLower 1).trans_eq (by ring1)
  have r1 (x y z : Canonical) :
      continuationReading steps ⟨y, z, x⟩ = continuationReading steps ⟨x, y, z⟩ :=
    continuationReading_rotate_one steps ⟨x, y, z⟩
  have r2 (x y z : Canonical) :
      continuationReading steps ⟨z, x, y⟩ = continuationReading steps ⟨x, y, z⟩ := by
    exact (r1 y z x).trans (r1 x y z)
  have abc := subdivide c a b (1 - firstTime) reverseLower reverseUpper
  rw [← reversePoint, r2 a b c, r2 p b c, r2 a b p] at abc
  have acd := subdivide a c d firstTime firstLower firstUpper
  change continuationReading steps ⟨a, c, d⟩ =
    continuationReading steps ⟨a, p, d⟩ + continuationReading steps ⟨p, c, d⟩ at acd
  have abd := subdivide b d a secondTime secondLower secondUpper
  rw [← secondPoint, r1 a b d, r1 a b p, r1 a p d] at abd
  have bcd := subdivide d b c (1 - secondTime)
    (Arithmetic.sub_nonneg_direct secondUpper)
    ((Arithmetic.sub_le_sub_left_direct secondLower 1).trans_eq (by ring1))
  have reverseSecond : p = Affine.line d (b - d) (1 - secondTime) := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - secondTime) = secondTime := by ring1
    rw [double]
    exact secondPoint
  rw [← reverseSecond, r2 b c d, r2 p c d] at bcd
  rw [abc, acd, abd, bcd]
  ring1

/-- Two diagonals of a triangle truncated along two edges have a bounded common point.

The first endpoint is on `b` to `c`, and the second is on `a` to `b`.
The construction includes endpoint coincidences and does not assume the
triangle is nondegenerate. -/
theorem truncatedTriangle_diagonal_point (a b c : Canonical) (u t : Rational)
    (uLower : 0 ≤ u) (uUpper : u ≤ 1) (tLower : 0 ≤ t) (tUpper : t ≤ 1) :
    let q := Affine.line b (c - b) u
    let m := Affine.line a (b - a) t
    ∃ x y : Rational, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      Affine.line q (a - q) x = Affine.line c (m - c) y := by
  let q := Affine.line b (c - b) u
  let m := Affine.line a (b - a) t
  by_cases endPoint : u = 1
  · have qEqual : q = c := by change Affine.line b (c - b) u = c; rw [endPoint, Affine.line_one]
    refine ⟨0, 0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    rw [Affine.line_zero, Affine.line_zero]
    exact qEqual
  · have uStrict : u < 1 := ⟨uUpper, fun reverse => endPoint (Basic.le_antisymm u 1 uUpper reverse)⟩
    let d := (1 - u) + u * t
    let y := (1 - u) / d
    let x := y * (1 - t)
    have leftPositive : 0 < 1 - u := Arithmetic.sub_pos_direct uStrict
    have productNonnegative : 0 ≤ u * t := Arithmetic.mul_nonneg_direct uLower tLower
    have dPositive : 0 < d := Arithmetic.add_pos_of_pos_of_nonneg_direct leftPositive productNonnegative
    have yLower : 0 ≤ y := Field.div_nonneg_direct leftPositive.le dPositive.le
    have numeratorBound : 1 - u ≤ d := by
      have h := Arithmetic.add_le_add_direct (show 1 - u ≤ 1 - u from le_rfl) productNonnegative
      exact (by simpa only [_root_.add_zero] using h)
    have yUpper : y ≤ 1 := by
      apply (Field.div_le_iff_pos dPositive).mpr
      exact numeratorBound.trans_eq (by ring1)
    have timeRemaining : 0 ≤ 1 - t := Arithmetic.sub_nonneg_direct tUpper
    have xLower : 0 ≤ x := Arithmetic.mul_nonneg_direct yLower timeRemaining
    have xUpper : x ≤ 1 := by
      have bound : 1 - t ≤ 1 := (Arithmetic.sub_le_sub_left_direct tLower 1).trans_eq (by ring1)
      have h := Arithmetic.mul_le_mul_of_nonneg_left_direct bound yLower
      exact (h.trans_eq (by ring1)).trans yUpper
    have yd : y * d = 1 - u := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ dPositive.ne'
    have weights : (1 - x) * (1 - u) = y * t := by
      calc
        _ = y * t + ((1 - u) - y * d) := by dsimp only [x, d]; ring1
        _ = _ := by rw [yd]; ring1
    refine ⟨x, y, xLower, xUpper, yLower, yUpper, ?_⟩
    apply Gaussian.Basic.ext
    · calc
        (Affine.line q (a - q) x).re = (Affine.line c (m - c) y).re +
            ((1 - x) * (1 - u) - y * t) * (b.re - c.re) := by
          simp only [q, m, x, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.sub_re,
            Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Cast.ofCoordinate_re,
            Gaussian.Cast.ofCoordinate_im]
          ring1
        _ = _ := by rw [weights]; ring1
    · calc
        (Affine.line q (a - q) x).im = (Affine.line c (m - c) y).im +
            ((1 - x) * (1 - u) - y * t) * (b.im - c.im) := by
          simp only [q, m, x, Affine.line, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
            Gaussian.Basic.sub_im, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
            Gaussian.Cast.ofCoordinate_im]
          ring1
        _ = _ := by rw [weights]; ring1

/-- A child crossing lies between the two original crossing points.

The first original vertex has a positive reading, the two other vertices have
nonpositive readings, and the subdividing point is still on the positive
side before the original first-edge crossing. The parameter, bounds and point
identity use the independently computed original and child fractions, including
unit fractions and coincident boundary points. -/
theorem childCrossing_between_originals (first last a b c : Canonical) (positive : Bool)
    (time : Rational)
    (apexPositive : 0 < AffineCut.reading positive first last a)
    (bOpposite : AffineCut.reading positive first last b ≤ 0)
    (cOpposite : AffineCut.reading positive first last c ≤ 0)
    (timeLower : 0 ≤ time)
    (timeBefore : time ≤ AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b))
    (middlePositive : 0 < AffineCut.reading positive first last (Affine.line a (b - a) time)) :
    let s := AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b)
    let v := AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last c)
    let m := Affine.line a (b - a) time
    let u := AffineCut.fraction (AffineCut.reading positive first last m)
      (AffineCut.reading positive first last c)
    let k := (time * (1 - u)) / s
    0 ≤ k ∧ k ≤ 1 ∧
      Affine.line m (c - m) u =
        Affine.line (Affine.line a (c - a) v)
          (Affine.line a (b - a) s - Affine.line a (c - a) v) k := by
  let A := AffineCut.reading positive first last a
  let B := AffineCut.reading positive first last b
  let C := AffineCut.reading positive first last c
  let s := AffineCut.fraction A B
  let v := AffineCut.fraction A C
  let m := Affine.line a (b - a) time
  let u := AffineCut.fraction (AffineCut.reading positive first last m) C
  let k := (time * (1 - u)) / s
  have sBounds : 0 < s ∧ s ≤ 1 := AffineCut.fraction_bounds apexPositive bOpposite
  have uBounds : 0 < u ∧ u ≤ 1 := AffineCut.fraction_bounds middlePositive cOpposite
  have restNonnegative : 0 ≤ 1 - u := Arithmetic.sub_nonneg_direct uBounds.2
  have kLower : 0 ≤ k := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct timeLower restNonnegative) sBounds.1.le
  have restUpper : 1 - u ≤ 1 := by
    exact (Arithmetic.sub_le_sub_left_direct uBounds.1.le 1).trans_eq (by ring1)
  have numeratorBound : time * (1 - u) ≤ s := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct restUpper timeLower
    have ident : time * 1 = time := by ring1
    rw [ident] at h
    exact h.trans timeBefore
  have kUpper : k ≤ 1 := by
    apply (Field.div_le_iff_pos sBounds.1).mpr
    exact numeratorBound.trans_eq (by ring1)
  have ks : k * s = time * (1 - u) :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ sBounds.1.ne'
  have pZero : A + s * (B - A) = 0 := AffineCut.fraction_zero apexPositive bOpposite
  have qZero : A + v * (C - A) = 0 := AffineCut.fraction_zero apexPositive cOpposite
  have middleReading : AffineCut.reading positive first last m = A + time * (B - A) :=
    AffineCut.reading_affine positive first last a b time
  have rZero : A + time * (B - A) + u * (C - (A + time * (B - A))) = 0 := by
    have h := AffineCut.fraction_zero middlePositive cOpposite
    change AffineCut.reading positive first last m + u *
      (C - AffineCut.reading positive first last m) = 0 at h
    rw [middleReading] at h
    exact h
  have weightedZero : A * (1 - k) + u * (C - A) = 0 := by
    calc
      _ = (A + time * (B - A) + u * (C - (A + time * (B - A)))) -
          k * (A + s * (B - A)) + (k * s - time * (1 - u)) * (B - A) := by ring1
      _ = 0 := by rw [rZero, pZero, ks]; ring1
  have productZero : A * (v * (1 - k) - u) = 0 := by
    calc
      _ = v * (A * (1 - k) + u * (C - A)) - u * (A + v * (C - A)) := by ring1
      _ = 0 := by rw [weightedZero, qZero]; ring1
  have inv := Rat.Fraction.Field.inv_mul_cancel A apexPositive.ne'
  have relation : v * (1 - k) = u := by
    have difference : v * (1 - k) - u = 0 := by
      calc
        _ = (A⁻¹ * A) * (v * (1 - k) - u) := by rw [inv]; ring1
        _ = A⁻¹ * (A * (v * (1 - k) - u)) := by ring1
        _ = 0 := by rw [productZero]; ring1
    calc
      _ = u + (v * (1 - k) - u) := by ring1
      _ = u := by rw [difference]; ring1
  refine ⟨kLower, kUpper, ?_⟩
  apply Gaussian.Basic.ext
  · calc
      (Affine.line m (c - m) u).re =
          (Affine.line (Affine.line a (c - a) v)
            (Affine.line a (b - a) s - Affine.line a (c - a) v) k).re +
          (time * (1 - u) - k * s) * (b.re - a.re) +
          (u - v * (1 - k)) * (c.re - a.re) := by
            simp only [m, Affine.line, Gaussian.Basic.add_re,
              Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
              Gaussian.Basic.mul_re, Gaussian.Cast.ofCoordinate_re,
              Gaussian.Cast.ofCoordinate_im]
            ring1
      _ = _ := by rw [ks, relation]; ring1
  · calc
      (Affine.line m (c - m) u).im =
          (Affine.line (Affine.line a (c - a) v)
            (Affine.line a (b - a) s - Affine.line a (c - a) v) k).im +
          (time * (1 - u) - k * s) * (b.im - a.im) +
          (u - v * (1 - k)) * (c.im - a.im) := by
            simp only [m, Affine.line, Gaussian.Basic.add_im,
              Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
              Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
              Gaussian.Cast.ofCoordinate_im]
            ring1
      _ = _ := by rw [ks, relation]; ring1

/-- A crossing to a subdivided opposite edge lies between the original two crossings.

The apex reading is strictly positive and both original opposite endpoint
readings are weakly nonpositive. Each original crossing and the crossing to
the affine split use their own exact fractions. The bounded comparison retains
endpoint and coincident crossing cases. -/
theorem oppositeEdgeCrossing_between_originals (first last a b c : Canonical) (positive : Bool)
    (time : Rational)
    (apexPositive : 0 < AffineCut.reading positive first last a)
    (bOpposite : AffineCut.reading positive first last b ≤ 0)
    (cOpposite : AffineCut.reading positive first last c ≤ 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let s := AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b)
    let v := AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last c)
    let m := Affine.line b (c - b) time
    let u := AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last m)
    let k := (s * time) / (v * (1 - time) + s * time)
    0 ≤ k ∧ k ≤ 1 ∧
      Affine.line a (m - a) u =
        Affine.line (Affine.line a (b - a) s)
          (Affine.line a (c - a) v - Affine.line a (b - a) s) k := by
  let A := AffineCut.reading positive first last a
  let B := AffineCut.reading positive first last b
  let C := AffineCut.reading positive first last c
  let s := AffineCut.fraction A B
  let v := AffineCut.fraction A C
  let m := Affine.line b (c - b) time
  let u := AffineCut.fraction A (AffineCut.reading positive first last m)
  let d := v * (1 - time) + s * time
  let k := (s * time) / d
  have sBounds : 0 < s ∧ s ≤ 1 := AffineCut.fraction_bounds apexPositive bOpposite
  have vBounds : 0 < v ∧ v ≤ 1 := AffineCut.fraction_bounds apexPositive cOpposite
  have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have leftNonnegative : 0 ≤ v * (1 - time) := Arithmetic.mul_nonneg_direct vBounds.1.le remaining
  have rightNonnegative : 0 ≤ s * time := Arithmetic.mul_nonneg_direct sBounds.1.le lower
  have denominatorPositive : 0 < d := by
    change 0 < v * (1 - time) + s * time
    by_cases atStart : time = 0
    · rw [atStart]
      have equal : v * (1 - 0) + s * 0 = v := by ring1
      rw [equal]
      exact vBounds.1
    · have timePositive : 0 < time :=
        ⟨lower, fun reverse => atStart (Basic.le_antisymm time 0 reverse lower)⟩
      exact Arithmetic.add_pos_of_nonneg_of_pos_direct leftNonnegative
        (Arithmetic.mul_pos_direct sBounds.1 timePositive)
  have kLower : 0 ≤ k := Field.div_nonneg_direct rightNonnegative denominatorPositive.le
  have numeratorBound : s * time ≤ d := by
    have h := Arithmetic.add_le_add_direct leftNonnegative (show s * time ≤ s * time from le_rfl)
    have zero : (0 : Rational) + s * time = s * time := by ring1
    rw [zero] at h
    exact h
  have kUpper : k ≤ 1 := by
    apply (Field.div_le_iff_pos denominatorPositive).mpr
    exact numeratorBound.trans_eq (by ring1)
  have kd : k * d = s * time := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  have pZero : A + s * (B - A) = 0 := AffineCut.fraction_zero apexPositive bOpposite
  have qZero : A + v * (C - A) = 0 := AffineCut.fraction_zero apexPositive cOpposite
  have middleReading : AffineCut.reading positive first last m = B + time * (C - B) :=
    AffineCut.reading_affine positive first last b c time
  have middleOpposite : AffineCut.reading positive first last m ≤ 0 := by
    rw [middleReading]
    have weighted := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct bOpposite remaining)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct cOpposite lower)
    have equal : B + time * (C - B) = (1 - time) * B + time * C := by ring1
    have zero : (1 - time) * 0 + time * 0 = 0 := by ring1
    rw [equal]
    exact weighted.trans_eq zero
  have rZero : A + u * (B + time * (C - B) - A) = 0 := by
    have h := AffineCut.fraction_zero apexPositive middleOpposite
    change A + u * (AffineCut.reading positive first last m - A) = 0 at h
    rw [middleReading] at h
    exact h
  have productZero : A * (s * v - u * d) = 0 := by
    calc
      _ = s * v * (A + u * (B + time * (C - B) - A)) -
          u * ((1 - time) * v * (A + s * (B - A)) + time * s * (A + v * (C - A))) := by ring1
      _ = 0 := by rw [rZero, pZero, qZero]; ring1
  have aInverse := Rat.Fraction.Field.inv_mul_cancel A apexPositive.ne'
  have relation : u * d = s * v := by
    have difference : s * v - u * d = 0 := by
      calc
        _ = (A⁻¹ * A) * (s * v - u * d) := by rw [aInverse]; ring1
        _ = A⁻¹ * (A * (s * v - u * d)) := by ring1
        _ = 0 := by rw [productZero]; ring1
    calc
      _ = s * v - (s * v - u * d) := by ring1
      _ = _ := by rw [difference]; ring1
  have dInverse := Rat.Fraction.Field.inv_mul_cancel d denominatorPositive.ne'
  have secondRelation : u * time = v * k := by
    have product : d * (u * time - v * k) = 0 := by
      calc
        _ = time * (u * d - s * v) - v * (k * d - s * time) := by ring1
        _ = 0 := by rw [relation, kd]; ring1
    have difference : u * time - v * k = 0 := by
      calc
        _ = (d⁻¹ * d) * (u * time - v * k) := by rw [dInverse]; ring1
        _ = d⁻¹ * (d * (u * time - v * k)) := by ring1
        _ = 0 := by rw [product]; ring1
    calc
      _ = v * k + (u * time - v * k) := by ring1
      _ = _ := by rw [difference]; ring1
  have firstRelation : u * (1 - time) = s * (1 - k) := by
    have product : d * (u * (1 - time) - s * (1 - k)) = 0 := by
      calc
        _ = (1 - time) * (u * d - s * v) + s * (k * d - s * time) := by ring1
        _ = 0 := by rw [relation, kd]; ring1
    have difference : u * (1 - time) - s * (1 - k) = 0 := by
      calc
        _ = (d⁻¹ * d) * (u * (1 - time) - s * (1 - k)) := by rw [dInverse]; ring1
        _ = d⁻¹ * (d * (u * (1 - time) - s * (1 - k))) := by ring1
        _ = 0 := by rw [product]; ring1
    calc
      _ = s * (1 - k) + (u * (1 - time) - s * (1 - k)) := by ring1
      _ = _ := by rw [difference]; ring1
  refine ⟨kLower, kUpper, ?_⟩
  apply Gaussian.Basic.ext
  · calc
      (Affine.line a (m - a) u).re =
          (Affine.line (Affine.line a (b - a) s)
            (Affine.line a (c - a) v - Affine.line a (b - a) s) k).re +
          (u * (1 - time) - s * (1 - k)) * (b.re - a.re) +
          (u * time - v * k) * (c.re - a.re) := by
            simp only [m, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.sub_re,
              Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Cast.ofCoordinate_re,
              Gaussian.Cast.ofCoordinate_im]
            ring1
      _ = _ := by rw [firstRelation, secondRelation]; ring1
  · calc
      (Affine.line a (m - a) u).im =
          (Affine.line (Affine.line a (b - a) s)
            (Affine.line a (c - a) v - Affine.line a (b - a) s) k).im +
          (u * (1 - time) - s * (1 - k)) * (b.im - a.im) +
          (u * time - v * k) * (c.im - a.im) := by
            simp only [m, Affine.line, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
              Gaussian.Basic.sub_im, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
              Gaussian.Cast.ofCoordinate_im]
            ring1
      _ = _ := by rw [firstRelation, secondRelation]; ring1

/-- Reversing a strict crossing and its cut side retains the same actual affine point.

Each direction uses its own crossing fraction and its own zero-reading law.
The endpoints must be strictly on opposite sides of the supplied line. -/
theorem crossingPoint_reverse (first last a b : Canonical) (positive : Bool)
    (aPositive : 0 < AffineCut.reading positive first last a)
    (bNegative : AffineCut.reading positive first last b < 0) :
    Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b)) =
    Affine.line b (a - b) (AffineCut.fraction (AffineCut.reading (!positive) first last b)
      (AffineCut.reading (!positive) first last a)) := by
  let A := AffineCut.reading positive first last a
  let B := AffineCut.reading positive first last b
  let s := AffineCut.fraction A B
  let t := AffineCut.fraction (AffineCut.reading (!positive) first last b)
    (AffineCut.reading (!positive) first last a)
  have bPositive : 0 < AffineCut.reading (!positive) first last b := by
    rw [AffineCut.reading_opposite]
    have h := Arithmetic.sub_pos_direct bNegative
    have eq : (0 : Rational) - B = -B := by ring1
    rw [eq] at h
    exact h
  have aOpposite : AffineCut.reading (!positive) first last a ≤ 0 := by
    rw [AffineCut.reading_opposite]
    have h := Arithmetic.neg_le_neg_direct aPositive.le
    have eq : -(0 : Rational) = 0 := by ring1
    rw [eq] at h
    exact h
  have forward : A + s * (B - A) = 0 := AffineCut.fraction_zero aPositive bNegative.le
  have reverse : -B + t * (-A - -B) = 0 := by
    have h := AffineCut.fraction_zero bPositive aOpposite
    change AffineCut.reading (!positive) first last b + t *
      (AffineCut.reading (!positive) first last a - AffineCut.reading (!positive) first last b) = 0 at h
    rw [AffineCut.reading_opposite, AffineCut.reading_opposite] at h
    exact h
  have denominatorPositive : 0 < A - B := Arithmetic.sub_pos_direct (bNegative.trans aPositive)
  have productZero : (A - B) * (1 - s - t) = 0 := by
    calc
      _ = (A + s * (B - A)) + (-B + t * (-A - -B)) := by ring1
      _ = 0 := by rw [forward, reverse]; ring1
  have inverse := Rat.Fraction.Field.inv_mul_cancel (A - B) denominatorPositive.ne'
  have parameter : s = 1 - t := by
    have difference : 1 - s - t = 0 := by
      calc
        _ = ((A - B)⁻¹ * (A - B)) * (1 - s - t) := by rw [inverse]; ring1
        _ = (A - B)⁻¹ * ((A - B) * (1 - s - t)) := by ring1
        _ = 0 := by rw [productZero]; ring1
    calc
      _ = (1 - t) - (1 - s - t) := by ring1
      _ = _ := by rw [difference]; ring1
  change Affine.line a (b - a) s = Affine.line b (a - b) t
  rw [parameter]
  exact (Affine.line_reverse a b t).symm

/-- A strict crossing ending on the cut retains that original endpoint.

The fraction is computed from the supplied readings and may be used by an
independently built crossing cache. -/
theorem crossingPoint_at_endpoint (first last a b : Canonical) (positive : Bool)
    (aPositive : 0 < AffineCut.reading positive first last a)
    (bZero : AffineCut.reading positive first last b = 0) :
    Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b)) = b := by
  let A := AffineCut.reading positive first last a
  have zero := AffineCut.fraction_zero aPositive (show AffineCut.reading positive first last b ≤ 0 by rw [bZero])
  rw [bZero] at zero
  have inverse := Rat.Fraction.Field.inv_mul_cancel A aPositive.ne'
  have fraction : AffineCut.fraction A 0 = 1 := by
    calc
      _ = (A⁻¹ * A) * AffineCut.fraction A 0 := by rw [inverse]; ring1
      _ = (A⁻¹ * A) - A⁻¹ * (A + AffineCut.fraction A 0 * (0 - A)) := by ring1
      _ = 1 := by rw [inverse, zero]; ring1
  rw [bZero, fraction, Affine.line_one]

/-- A zero reading on the segment has the computed original crossing parameter. -/
private theorem crossing_parameter_of_zero (first last a b : Canonical) (positive : Bool) (time : Rational)
    (aPositive : 0 < AffineCut.reading positive first last a)
    (bOpposite : AffineCut.reading positive first last b ≤ 0)
    (zero : AffineCut.reading positive first last (Affine.line a (b - a) time) = 0) :
    time = AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b) := by
  let A := AffineCut.reading positive first last a
  let B := AffineCut.reading positive first last b
  let s := AffineCut.fraction A B
  have atTime : A + time * (B - A) = 0 := by
    have h := AffineCut.reading_affine positive first last a b time
    rw [zero] at h
    exact h.symm
  have atCrossing : A + s * (B - A) = 0 := AffineCut.fraction_zero aPositive bOpposite
  have positiveDifference : 0 < A - B := Arithmetic.sub_pos_direct (bOpposite.trans_lt aPositive)
  have nonzero : B - A ≠ 0 := by
    intro h
    have equality : A - B = 0 := by
      calc
        _ = -(B - A) := by ring1
        _ = 0 := by rw [h]; ring1
    exact positiveDifference.ne' equality
  change time = s
  apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (A + time * (B - A)) - A := by ring1
    _ = (A + s * (B - A)) - A := by rw [atTime, atCrossing]
    _ = _ := by ring1

/-- A crossing is unchanged when its positive endpoint is moved along the same edge.

The original and subdivided edges use their own crossing fractions. Their
positive first endpoints and common weakly opposite second endpoint force the
same affine point without assuming a nondegenerate triangle. -/
theorem crossingPoint_subsegment (first last a b : Canonical) (positive : Bool) (time : Rational)
    (aPositive : 0 < AffineCut.reading positive first last a)
    (bOpposite : AffineCut.reading positive first last b ≤ 0)
    (middlePositive : 0 < AffineCut.reading positive first last (Affine.line a (b - a) time)) :
    let m := Affine.line a (b - a) time
    Affine.line m (b - m) (AffineCut.fraction (AffineCut.reading positive first last m)
      (AffineCut.reading positive first last b)) =
    Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b)) := by
  let A := AffineCut.reading positive first last a
  let B := AffineCut.reading positive first last b
  let s := AffineCut.fraction A B
  let m := Affine.line a (b - a) time
  let w := AffineCut.fraction (AffineCut.reading positive first last m) B
  have pZero : A + s * (B - A) = 0 := AffineCut.fraction_zero aPositive bOpposite
  have childReading : AffineCut.reading positive first last m = A + time * (B - A) :=
    AffineCut.reading_affine positive first last a b time
  have rZero : A + time * (B - A) + w * (B - (A + time * (B - A))) = 0 := by
    have h := AffineCut.fraction_zero middlePositive bOpposite
    change AffineCut.reading positive first last m + w * (B - AffineCut.reading positive first last m) = 0 at h
    rw [childReading] at h
    exact h
  have denominatorPositive : 0 < A - B := Arithmetic.sub_pos_direct (bOpposite.trans_lt aPositive)
  have productZero : (A - B) * (s - (time + w * (1 - time))) = 0 := by
    calc
      _ = (A + time * (B - A) + w * (B - (A + time * (B - A)))) -
        (A + s * (B - A)) := by ring1
      _ = 0 := by rw [rZero, pZero]; ring1
  have inverse := Rat.Fraction.Field.inv_mul_cancel (A - B) denominatorPositive.ne'
  have parameters : s = time + w * (1 - time) := by
    have difference : s - (time + w * (1 - time)) = 0 := by
      calc
        _ = ((A - B)⁻¹ * (A - B)) * (s - (time + w * (1 - time))) := by rw [inverse]; ring1
        _ = (A - B)⁻¹ * ((A - B) * (s - (time + w * (1 - time)))) := by ring1
        _ = 0 := by rw [productZero]; ring1
    calc
      _ = (time + w * (1 - time)) + (s - (time + w * (1 - time))) := by ring1
      _ = _ := by rw [difference]; ring1
  change Affine.line m (b - m) w = Affine.line a (b - a) s
  calc
    _ = Affine.line (Affine.line a (b - a) time)
      (Affine.line a (b - a) 1 - Affine.line a (b - a) time) w := by rw [Affine.line_one]
    _ = Affine.line a (b - a) (time + w * (1 - time)) := Affine.line_interpolate a (b - a) time 1 w
    _ = _ := by rw [← parameters]

/-- The first child crossing on a subdivided edge is the retained original crossing.

Both independently computed crossing caches retain their own fractions and
points. Their positive apex readings and common opposite endpoint identify
the same affine point without a separate nondegeneracy assumption. -/
theorem childFirstCrossing_eq_original {first last : Canonical}
    {triangle childTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {childApex : AffineCut.Apex first last childTriangle}
    (original : AffineCut.CrossingCache first last triangle apex)
    (child : AffineCut.CrossingCache first last childTriangle childApex) (time : Rational)
    (sameSide : childApex.2.val = apex.2.val)
    (firstEq : child.original.first = Affine.line original.original.first
      (original.original.second - original.original.first) time)
    (secondEq : child.original.second = original.original.second) :
    child.points.1 = original.points.1 := by
  let a := original.original.first
  let b := original.original.second
  let m := Affine.line a (b - a) time
  let positive := apex.2.val
  have middlePositive : 0 < AffineCut.reading positive first last m := by
    have h := child.readings.1
    rw [sameSide, firstEq] at h
    exact h
  have pEq : original.points.1 = Affine.line a (b - a)
      (AffineCut.fraction (AffineCut.reading positive first last a) (AffineCut.reading positive first last b)) := by
    have h := congrArg Prod.fst original.points_eq
    rw [original.fractions_eq] at h
    exact h
  have qEq : child.points.1 = Affine.line m (b - m)
      (AffineCut.fraction (AffineCut.reading positive first last m) (AffineCut.reading positive first last b)) := by
    have h := congrArg Prod.fst child.points_eq
    rw [child.fractions_eq, sameSide, firstEq, secondEq] at h
    exact h
  rw [pEq, qEq]
  exact crossingPoint_subsegment first last a b positive time original.readings.1
    original.readings.2.1 middlePositive

/-- A retained child crossing lies between the two retained original crossings.

The child cache must retain the same side, with its first vertex equal to the
subdivision point and its third vertex equal to the original third vertex.
The result uses the two caches' own fractions and points, including coincident
boundary points. -/
theorem childCrossing_between_caches {first last : Canonical}
    {triangle childTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {childApex : AffineCut.Apex first last childTriangle}
    (original : AffineCut.CrossingCache first last triangle apex)
    (child : AffineCut.CrossingCache first last childTriangle childApex) (time : Rational)
    (sameSide : childApex.2.val = apex.2.val)
    (firstEq : child.original.first = Affine.line original.original.first
      (original.original.second - original.original.first) time)
    (thirdEq : child.original.third = original.original.third)
    (lower : 0 ≤ time) (before : time ≤ original.fractions.1) :
    let k := (time * (1 - child.fractions.2)) / original.fractions.1
    0 ≤ k ∧ k ≤ 1 ∧ child.points.2 =
      Affine.line original.points.2 (original.points.1 - original.points.2) k := by
  let a := original.original.first
  let b := original.original.second
  let c := original.original.third
  let m := Affine.line a (b - a) time
  let positive := apex.2.val
  have childPositive : 0 < AffineCut.reading positive first last m := by
    have h := child.readings.1
    rw [sameSide, firstEq] at h
    exact h
  have sEq : original.fractions.1 = AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b) := congrArg Prod.fst original.fractions_eq
  have vEq : original.fractions.2 = AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last c) := congrArg Prod.snd original.fractions_eq
  have uEq : child.fractions.2 = AffineCut.fraction (AffineCut.reading positive first last m)
      (AffineCut.reading positive first last c) := by
    have h := congrArg Prod.snd child.fractions_eq
    rw [sameSide, firstEq, thirdEq] at h
    exact h
  have before' : time ≤ AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b) := by
    rw [← sEq]
    exact before
  have bounded := childCrossing_between_originals first last a b c positive time original.readings.1
    original.readings.2.1 original.readings.2.2 lower before' childPositive
  dsimp only at bounded
  rw [← sEq, ← vEq, ← uEq] at bounded
  have pEq : original.points.1 = Affine.line a (b - a) original.fractions.1 :=
    congrArg Prod.fst original.points_eq
  have qEq : original.points.2 = Affine.line a (c - a) original.fractions.2 :=
    congrArg Prod.snd original.points_eq
  have rEq : child.points.2 = Affine.line m (c - m) child.fractions.2 := by
    have h := congrArg Prod.snd child.points_eq
    rw [firstEq, thirdEq] at h
    exact h
  rw [rEq, pEq, qEq]
  exact bounded

/-- The retained child crossing refines an original fan through the same suffix.

The supplied suffix subdivision law is used only after deriving the child's
bounded position from the two retained caches. Cyclic rotation preserves the
signed order of the three displayed fan occurrences. -/
theorem continuationReading_refine_cached_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    {first last : Canonical} {triangle childTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {childApex : AffineCut.Apex first last childTriangle}
    (original : AffineCut.CrossingCache first last triangle apex)
    (child : AffineCut.CrossingCache first last childTriangle childApex) (time : Rational)
    (sameSide : childApex.2.val = apex.2.val)
    (firstEq : child.original.first = Affine.line original.original.first
      (original.original.second - original.original.first) time)
    (thirdEq : child.original.third = original.original.third)
    (lower : 0 ≤ time) (before : time ≤ original.fractions.1) :
    continuationReading steps ⟨original.points.1, original.original.third, original.points.2⟩ =
      continuationReading steps ⟨original.points.1, original.original.third, child.points.2⟩ +
        continuationReading steps ⟨child.points.2, original.original.third, original.points.2⟩ := by
  let p := original.points.1
  let q := original.points.2
  let r := child.points.2
  let c := original.original.third
  let k := (time * (1 - child.fractions.2)) / original.fractions.1
  have bounds := childCrossing_between_caches original child time sameSide firstEq thirdEq lower before
  change 0 ≤ k ∧ k ≤ 1 ∧ r = Affine.line q (p - q) k at bounds
  have split := subdivide q p c k bounds.1 bounds.2.1
  rw [← bounds.2.2] at split
  have rotateTwo (x y z : Canonical) :
      continuationReading steps ⟨z, x, y⟩ = continuationReading steps ⟨x, y, z⟩ := by
    exact (continuationReading_rotate_one steps ⟨y, z, x⟩).trans
      (continuationReading_rotate_one steps ⟨x, y, z⟩)
  rw [rotateTwo p c q, rotateTwo r c q, rotateTwo p c r] at split
  change continuationReading steps ⟨p, c, q⟩ =
    continuationReading steps ⟨p, c, r⟩ + continuationReading steps ⟨r, c, q⟩
  rw [split]
  ring1

/-- The original and independently retained child crossings refine the same continued fan.

Both cached points of the child are used in their original order. The two
cached triangles retain the same cut side, and their cyclic original vertices
identify the subdivided edge and common third vertex. The supplied subdivision
law is the induction hypothesis for the same actual suffix. -/
theorem continuationReading_refine_original_child_fans
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    {first last : Canonical} {triangle childTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {childApex : AffineCut.Apex first last childTriangle}
    (original : AffineCut.CrossingCache first last triangle apex)
    (child : AffineCut.CrossingCache first last childTriangle childApex) (time : Rational)
    (sameSide : childApex.2.val = apex.2.val)
    (firstEq : child.original.first = Affine.line original.original.first
      (original.original.second - original.original.first) time)
    (secondEq : child.original.second = original.original.second)
    (thirdEq : child.original.third = original.original.third)
    (lower : 0 ≤ time) (before : time ≤ original.fractions.1) :
    continuationReading steps ⟨original.points.1, original.original.third, original.points.2⟩ =
      continuationReading steps ⟨child.points.1, original.original.third, child.points.2⟩ +
        continuationReading steps ⟨child.points.2, original.original.third, original.points.2⟩ := by
  rw [childFirstCrossing_eq_original original child time sameSide firstEq secondEq]
  exact continuationReading_refine_cached_crossing steps subdivide original child time sameSide firstEq
    thirdEq lower before

/-- A strict crossing is unchanged when its opposite endpoint moves past the crossing on the same segment. -/
private theorem crossing_after_subdivision (first last a b : Canonical) (positive : Bool) (time : Rational)
    (aPositive : 0 < AffineCut.reading positive first last a)
    (bNegative : AffineCut.reading positive first last b < 0)
    (middleNegative : AffineCut.reading positive first last (Affine.line a (b - a) time) < 0) :
    let m := Affine.line a (b - a) time
    Affine.line a (m - a) (AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last m)) =
    Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b)) := by
  let m := Affine.line a (b - a) time
  have reverseMiddle : Affine.line b (a - b) (1 - time) = m := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - time) = time := by ring1
    rw [double]
  have bPositive : 0 < AffineCut.reading (!positive) first last b := by
    rw [AffineCut.reading_opposite]
    have h := Arithmetic.neg_lt_neg_direct bNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have aOpposite : AffineCut.reading (!positive) first last a ≤ 0 := by
    rw [AffineCut.reading_opposite]
    have h := Arithmetic.neg_le_neg_direct aPositive.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have mPositive : 0 < AffineCut.reading (!positive) first last m := by
    rw [AffineCut.reading_opposite]
    have h := Arithmetic.neg_lt_neg_direct middleNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have reversePositive : 0 < AffineCut.reading (!positive) first last
      (Affine.line b (a - b) (1 - time)) := by
    rw [reverseMiddle]
    exact mPositive
  have child := crossingPoint_subsegment first last b a (!positive) (1 - time)
    bPositive aOpposite reversePositive
  dsimp only at child
  rw [reverseMiddle] at child
  have originalReverse := crossingPoint_reverse first last a b positive aPositive bNegative
  have childReverse := crossingPoint_reverse first last a m positive aPositive middleNegative
  change Affine.line a (m - a) (AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last m)) = _
  exact childReverse.trans (child.trans originalReverse.symm)

/-- A positive split point lies on the bounded segment to the original crossing. -/
private theorem split_before_crossing_parameter (first last a b : Canonical) (positive : Bool) (time : Rational)
    (aPositive : 0 < AffineCut.reading positive first last a)
    (bOpposite : AffineCut.reading positive first last b ≤ 0)
    (middlePositive : 0 < AffineCut.reading positive first last (Affine.line a (b - a) time))
    (lower : 0 ≤ time) :
    let s := AffineCut.fraction (AffineCut.reading positive first last a) (AffineCut.reading positive first last b)
    let p := Affine.line a (b - a) s
    let k := time / s
    0 ≤ k ∧ k ≤ 1 ∧ Affine.line a (b - a) time = Affine.line a (p - a) k := by
  let A := AffineCut.reading positive first last a
  let B := AffineCut.reading positive first last b
  let s := AffineCut.fraction A B
  let p := Affine.line a (b - a) s
  let k := time / s
  have sBounds := AffineCut.fraction_bounds aPositive bOpposite
  have zero : A + s * (B - A) = 0 := AffineCut.fraction_zero aPositive bOpposite
  have directionPositive : 0 < A - B := Arithmetic.sub_pos_direct (bOpposite.trans_lt aPositive)
  have middle : 0 < A + time * (B - A) := by
    have h := middlePositive
    rw [AffineCut.reading_affine] at h
    exact h
  have nonnegative : 0 ≤ A - time * (A - B) := by
    have equal : A + time * (B - A) = A - time * (A - B) := by ring1
    rw [← equal]
    exact middle.le
  have timeBound : time * (A - B) ≤ A := Arithmetic.le_of_sub_nonneg_direct nonnegative
  have crossingEq : s * (A - B) = A := by
    calc
      _ = A - (A + s * (B - A)) := by ring1
      _ = A := by rw [zero]; ring1
  have before : time ≤ s := Arithmetic.le_of_mul_le_mul_right_direct
    (timeBound.trans_eq crossingEq.symm) directionPositive
  have kLower : 0 ≤ k := Field.div_nonneg_direct lower sBounds.1.le
  have kUpper : k ≤ 1 := by
    apply (Field.div_le_iff_pos sBounds.1).mpr
    exact before.trans_eq (by ring1)
  have cancel : k * s = time := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ sBounds.1.ne'
  have interpolation : 0 + k * (s - 0) = time := by
    calc
      _ = k * s := by ring1
      _ = time := cancel
  refine ⟨kLower, kUpper, ?_⟩
  calc
    _ = Affine.line a (b - a) (0 + k * (s - 0)) := by rw [interpolation]
    _ = Affine.line (Affine.line a (b - a) 0)
      (Affine.line a (b - a) s - Affine.line a (b - a) 0) k :=
        (Affine.line_interpolate a (b - a) 0 s k).symm
    _ = _ := by rw [Affine.line_zero]

/-- A strictly selected split lies between the original crossing and the endpoint. -/
private theorem split_after_crossing_parameter (first last a b : Canonical) (positive : Bool) (time : Rational)
    (aPositive : 0 < AffineCut.reading positive first last a)
    (bNegative : AffineCut.reading positive first last b < 0)
    (middleNegative : AffineCut.reading positive first last (Affine.line a (b - a) time) < 0)
    (upper : time ≤ 1) :
    let s := AffineCut.fraction (AffineCut.reading positive first last a) (AffineCut.reading positive first last b)
    let p := Affine.line a (b - a) s
    let k := (time - s) / (1 - s)
    0 ≤ k ∧ k ≤ 1 ∧ Affine.line a (b - a) time = Affine.line p (b - p) k := by
  let A := AffineCut.reading positive first last a
  let B := AffineCut.reading positive first last b
  let s := AffineCut.fraction A B
  let p := Affine.line a (b - a) s
  let k := (time - s) / (1 - s)
  have sBounds := AffineCut.fraction_bounds aPositive bNegative.le
  have zero : A + s * (B - A) = 0 := AffineCut.fraction_zero aPositive bNegative.le
  have sNotOne : s ≠ 1 := by
    intro h
    rw [h] at zero
    have bZero : B = 0 := by
      calc
        _ = A + 1 * (B - A) := by ring1
        _ = 0 := zero
    exact bNegative.ne bZero
  have sStrict : s < 1 := ⟨sBounds.2, fun h => sNotOne (Basic.le_antisymm s 1 sBounds.2 h)⟩
  have denominatorPositive : 0 < 1 - s := Arithmetic.sub_pos_direct sStrict
  have directionPositive : 0 < A - B := Arithmetic.sub_pos_direct (bNegative.trans aPositive)
  have middle : A + time * (B - A) < 0 := by
    have h := middleNegative
    rw [AffineCut.reading_affine] at h
    exact h
  have scaledNonnegative : 0 ≤ time * (A - B) - A := by
    have h := Arithmetic.neg_le_neg_direct middle.le
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    have equal : -(A + time * (B - A)) = time * (A - B) - A := by ring1
    rw [equal] at h
    exact h
  have scaledBound : A ≤ time * (A - B) := Arithmetic.le_of_sub_nonneg_direct scaledNonnegative
  have crossingEq : s * (A - B) = A := by
    calc
      _ = A - (A + s * (B - A)) := by ring1
      _ = A := by rw [zero]; ring1
  have sBefore : s ≤ time := Arithmetic.le_of_mul_le_mul_right_direct
    (crossingEq.trans_le scaledBound) directionPositive
  have kLower : 0 ≤ k := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct sBefore) denominatorPositive.le
  have kUpper : k ≤ 1 := by
    apply (Field.div_le_iff_pos denominatorPositive).mpr
    exact (Arithmetic.sub_le_sub_right_direct upper s).trans_eq (by ring1)
  have cancel : k * (1 - s) = time - s :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  have interpolation : s + k * (1 - s) = time := by rw [cancel]; ring1
  refine ⟨kLower, kUpper, ?_⟩
  calc
    _ = Affine.line a (b - a) (s + k * (1 - s)) := by rw [interpolation]
    _ = Affine.line (Affine.line a (b - a) s)
      (Affine.line a (b - a) 1 - Affine.line a (b - a) s) k :=
        (Affine.line_interpolate a (b - a) s 1 k).symm
    _ = _ := by rw [Affine.line_one]

/-- A first-positive strict crossing retains its actual small and large polygons. -/
private theorem polygons_first_positive (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Point Rational)
    (cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (ClippedTriangle.triangle a b c))
    (firstPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical a))
    (secondNegative : AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical b) < 0)
    (thirdNegative : AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical c) < 0) :
    let p := ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) true a b
    let q := ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) true a c
    ClippedTriangle.polygons cache = ([a, p, q], [p, b, c, q]) := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let t := ClippedTriangle.triangle a b c
  have notUpper : ¬ (0 ≤ AffineCut.level first last t.first ∧
      0 ≤ AffineCut.level first last t.second ∧ 0 ≤ AffineCut.level first last t.third) :=
    fun h => secondNegative.2 h.2.1
  have notLower : ¬ (AffineCut.level first last t.first ≤ 0 ∧
      AffineCut.level first last t.second ≤ 0 ∧ AffineCut.level first last t.third ≤ 0) :=
    fun h => firstPositive.2 h.1
  have ha : 0 ≤ AffineCut.level first last t.first := firstPositive.le
  have hb : ¬ 0 ≤ AffineCut.level first last t.second := secondNegative.2
  have hc : ¬ 0 ≤ AffineCut.level first last t.third := thirdNegative.2
  have selector : ClippedTriangle.signChoice first last t = (0, true) := by
    simp only [-eq_self, -iff_self, ClippedTriangle.signChoice, ite_eq_left ha, ite_eq_right hb, ite_eq_right hc]
    rfl
  have choice := (ClippedTriangle.cachedChoice_eq cache).trans
    (ClippedTriangle.crossingChoice_of_crossing first last t notUpper notLower)
  rw [selector] at choice
  rcases cache with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  change ClippedTriangle.classificationChoice branch = some (0, true) at choice
  cases branch with
  | inl line => cases choice
  | inr rest =>
    cases rest with
    | inl side => cases choice
    | inr apex =>
      have selection : (apex.1, apex.2.val) = (0, true) := Option.some.inj choice
      have turn : apex.1 = 0 := congrArg Prod.fst selection
      have side : apex.2.val = true := congrArg Prod.snd selection
      have original : work.val.original = ClippedTriangle.triangle a b c :=
        work.val.original_eq.trans ((congrArg (AffineCut.rotate (ClippedTriangle.triangle a b c)) turn).trans
          (AffineCut.rotate_zero _))
      change ((ClippedTriangle.polygonsFromWork _ _ (ClippedTriangle.triangle a b c)
        (.inr (.inr apex)) work).1.map ClippedTriangle.toPoint,
        (ClippedTriangle.polygonsFromWork _ _ (ClippedTriangle.triangle a b c)
          (.inr (.inr apex)) work).2.map ClippedTriangle.toPoint) = _
      simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, side,
        ite_eq_left (show (true : Bool) = true from rfl), List.map_cons, List.map_nil]
      rw [work.val.points_eq, work.val.fractions_eq, original, side]
      rfl

/-- A first-positive crossing retains its actual selected triangle through every suffix.

The other two vertices are strictly negative. The output uses the two actual
oriented intersections from the original positive-apex crossing cache. -/
theorem continuationReading_first_positive
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical)
    (inside : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (outsideB : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (outsideC : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0) :
    let p := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) true (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))
    let q := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) true (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c))
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ = continuationReading steps ⟨a, p, q⟩ := by
  have shape := polygons_first_positive axis cut
    (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)
    (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
      (ClippedTriangle.toPoint c)) inside outsideB outsideC
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (fanCenter (selected true (ClippedTriangle.polygons
        (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
          (ClippedTriangle.toPoint c)))))
        (selected true (ClippedTriangle.polygons
          (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
            (ClippedTriangle.toPoint c)))) ++ [])) = _
  rw [shape]
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (ClippedTriangle.toPoint a)
        [ClippedTriangle.toPoint a,
          ClippedTriangle.toPoint (ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint
            (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) true
              (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))),
          ClippedTriangle.toPoint (ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint
            (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) true
              (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c)))] ++ [])) = _
  rw [List.append_nil, continueCuts_whole_fan]
  rfl

/-- A first-negative crossing retains its two selected fan occurrences through every suffix.

The two vertices are the actual intersections computed by the original cut.
Repeated boundary vertices remain present in the signed fan. -/
theorem continuationReading_first_negative
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical)
    (outside : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (insideB : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (insideC : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (strict : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b ∨
      0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c) :
    let p := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) false (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))
    let q := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) false (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c))
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading steps ⟨p, b, c⟩ + continuationReading steps ⟨p, c, q⟩ := by
  have shape := ClippedTriangle.polygons_first_negative axis cut
    (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)
    (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
      (ClippedTriangle.toPoint c)) outside insideB insideC strict
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (fanCenter (selected true (ClippedTriangle.polygons
        (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
          (ClippedTriangle.toPoint c)))))
        (selected true (ClippedTriangle.polygons
          (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
            (ClippedTriangle.toPoint c)))) ++ [])) = _
  rw [shape]
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles
        (ClippedTriangle.toPoint (ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint
          (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) false
          (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))))
        [ClippedTriangle.toPoint (ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint
          (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) false
          (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))), ClippedTriangle.toPoint b,
          ClippedTriangle.toPoint c, ClippedTriangle.toPoint (ClippedTriangle.toCanonical
            (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
              (ClippedTriangle.lineEnd axis cut) false (ClippedTriangle.toPoint a)
              (ClippedTriangle.toPoint c)))] ++ [])) = _
  rw [List.append_nil, continueCuts_quadrilateral_fan]
  change CoordinateFan.areaSum (continueCuts steps ([_] ++ [_])) = _
  rw [continueCuts_area_append]
  rfl

/-- A first-negative crossing retains its actual small polygon through every suffix.

The first vertex is strictly negative and the other two are nonnegative, at
least one strictly so. The two intersections come from the original cache. -/
theorem continuationReading_first_negative_small
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical)
    (outside : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (insideB : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (insideC : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (strict : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b ∨
      0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c) :
    let p := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) false (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))
    let q := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) false (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c))
    continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ = continuationReading steps ⟨a, p, q⟩ := by
  have shape := ClippedTriangle.polygons_first_negative axis cut
    (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)
    (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
      (ClippedTriangle.toPoint c)) outside insideB insideC strict
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (fanCenter (selected false (ClippedTriangle.polygons
        (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
          (ClippedTriangle.toPoint c)))))
        (selected false (ClippedTriangle.polygons
          (ClippedTriangle.build axis cut (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)
            (ClippedTriangle.toPoint c)))) ++ [])) = _
  rw [shape]
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (ClippedTriangle.toPoint a)
        [ClippedTriangle.toPoint a,
          ClippedTriangle.toPoint (ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint
            (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) false
              (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))),
          ClippedTriangle.toPoint (ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint
            (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) false
              (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c)))] ++ [])) = _
  rw [List.append_nil, continueCuts_whole_fan]
  rfl

/-- Independently cut original and child fans agree in a strict first-crossing configuration.

The original and second-child caches retain the same negative apex side and
its actual subdivided edge and third vertex. The split remains strictly outside
the selected half and no later-cut equality is assumed beyond the suffix
subdivision induction hypothesis. The first child is independently cut after
cyclically rotating its positive vertex to the apex. -/
theorem continuationReading_subdivide_first_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational)
    {triangle childTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle}
    {childApex : AffineCut.Apex (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) childTriangle}
    (original : AffineCut.CrossingCache _ _ triangle apex)
    (child : AffineCut.CrossingCache _ _ childTriangle childApex) (time : Rational)
    (originalSide : apex.2.val = false) (sameSide : childApex.2.val = apex.2.val)
    (firstEq : child.original.first = Affine.line original.original.first
      (original.original.second - original.original.first) time)
    (secondEq : child.original.second = original.original.second)
    (thirdEq : child.original.third = original.original.third)
    (lower : 0 ≤ time) (before : time ≤ original.fractions.1)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      original.original.first < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      original.original.second)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      original.original.third)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line original.original.first (original.original.second - original.original.first) time) < 0) :
    let a := original.original.first
    let b := original.original.second
    let c := original.original.third
    let m := Affine.line a (b - a) time
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let a := original.original.first
  let b := original.original.second
  let c := original.original.third
  let m := Affine.line a (b - a) time
  let p := original.points.1
  let q := original.points.2
  let childP := child.points.1
  let r := child.points.2
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [ClippedTriangle.reading_axis] at h
    cases axis with
    | x => rw [ClippedTriangle.level_x]; exact h
    | y => rw [ClippedTriangle.level_y]; exact h
  have aReading : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct aNegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have mReading : 0 < AffineCut.reading false first last m := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct middleNegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have cReading : AffineCut.reading false first last c < 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct cPositive
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have pEq : p = Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading false first last a)
      (AffineCut.reading false first last b)) := by
    have h := congrArg Prod.fst original.points_eq
    have fraction := congrArg Prod.fst original.fractions_eq
    change original.fractions.1 = AffineCut.fraction (AffineCut.reading apex.2.val first last a)
      (AffineCut.reading apex.2.val first last b) at fraction
    rw [fraction, originalSide] at h
    exact h
  have qEq : q = Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading false first last a)
      (AffineCut.reading false first last c)) := by
    have h := congrArg Prod.snd original.points_eq
    have fraction := congrArg Prod.snd original.fractions_eq
    change original.fractions.2 = AffineCut.fraction (AffineCut.reading apex.2.val first last a)
      (AffineCut.reading apex.2.val first last c) at fraction
    rw [fraction, originalSide] at h
    exact h
  have childPEq : childP = Affine.line m (b - m) (AffineCut.fraction (AffineCut.reading false first last m)
      (AffineCut.reading false first last b)) := by
    have h := congrArg Prod.fst child.points_eq
    have fraction := congrArg Prod.fst child.fractions_eq
    change child.fractions.1 = AffineCut.fraction (AffineCut.reading childApex.2.val first last child.original.first)
      (AffineCut.reading childApex.2.val first last child.original.second) at fraction
    rw [fraction, sameSide, originalSide, firstEq, secondEq] at h
    exact h
  have rEq : r = Affine.line m (c - m) (AffineCut.fraction (AffineCut.reading false first last m)
      (AffineCut.reading false first last c)) := by
    have h := congrArg Prod.snd child.points_eq
    have fraction := congrArg Prod.snd child.fractions_eq
    change child.fractions.2 = AffineCut.fraction (AffineCut.reading childApex.2.val first last child.original.first)
      (AffineCut.reading childApex.2.val first last child.original.third) at fraction
    rw [fraction, sameSide, originalSide, firstEq, thirdEq] at h
    exact h
  have originalReading := continuationReading_first_negative steps axis cut a b c aNegative bNonnegative
    cPositive.le (Or.inr cPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨Affine.line a (b - a) (AffineCut.fraction
      (AffineCut.reading false first last a) (AffineCut.reading false first last b)), b, c⟩ +
    continuationReading steps ⟨Affine.line a (b - a) (AffineCut.fraction
      (AffineCut.reading false first last a) (AffineCut.reading false first last b)), c,
      Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading false first last a)
        (AffineCut.reading false first last c))⟩ at originalReading
  rw [← pEq, ← qEq] at originalReading
  have childReading := continuationReading_first_negative steps axis cut m b c middleNegative bNonnegative
    cPositive.le (Or.inr cPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ =
    continuationReading steps ⟨Affine.line m (b - m) (AffineCut.fraction
      (AffineCut.reading false first last m) (AffineCut.reading false first last b)), b, c⟩ +
    continuationReading steps ⟨Affine.line m (b - m) (AffineCut.fraction
      (AffineCut.reading false first last m) (AffineCut.reading false first last b)), c,
      Affine.line m (c - m) (AffineCut.fraction (AffineCut.reading false first last m)
        (AffineCut.reading false first last c))⟩ at childReading
  rw [← childPEq, ← rEq] at childReading
  have firstReading := continuationReading_first_positive steps axis cut c a m cPositive aNegative middleNegative
  have reverseQ := crossingPoint_reverse first last a c false aReading cReading
  have reverseR := crossingPoint_reverse first last m c false mReading cReading
  rw [Bool.not_false] at reverseQ reverseR
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, m⟩ =
    continuationReading steps ⟨c,
      Affine.line c (a - c) (AffineCut.fraction (AffineCut.reading true first last c)
        (AffineCut.reading true first last a)),
      Affine.line c (m - c) (AffineCut.fraction (AffineCut.reading true first last c)
        (AffineCut.reading true first last m))⟩ at firstReading
  rw [← reverseQ, ← reverseR, ← qEq, ← rEq] at firstReading
  have rotatedFirst : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
      continuationReading steps ⟨r, c, q⟩ := by
    have turn1 := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, m, c⟩
    have turn2 := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, c, a⟩
    have turn3 := continuationReading_rotate_one steps ⟨r, c, q⟩
    exact (turn2.trans turn1).symm.trans (firstReading.trans turn3)
  have comparison := continuationReading_refine_original_child_fans steps subdivide original child time
    sameSide firstEq secondEq thirdEq lower before
  change continuationReading steps ⟨p, c, q⟩ =
    continuationReading steps ⟨childP, c, r⟩ + continuationReading steps ⟨r, c, q⟩ at comparison
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  have samePoint : childP = p := childFirstCrossing_eq_original original child time sameSide firstEq secondEq
  rw [originalReading, rotatedFirst, childReading, comparison, samePoint]
  ring1

/-- An original strict crossing and its independently cut children agree before the first edge crossing.

Both original classifiers and crossing work are obtained from their actual
axis cuts. The first vertex and split point are strictly outside, the second
is weakly inside and the third is strictly inside the selected half. The
same-suffix subdivision law is the only inductive reading hypothesis. -/
theorem continuationReading_subdivide_before_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) < 0)
    (lower : 0 ≤ time) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let originalCut : AffineCut.Cut first last ⟨a, b, c⟩ := ClippedTriangle.build axis cut
    (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)
  let childCut : AffineCut.Cut first last ⟨m, b, c⟩ := ClippedTriangle.build axis cut
    (ClippedTriangle.toPoint m) (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)
  have originalChoice : ClippedTriangle.cachedChoice originalCut = some (0, false) :=
    (ClippedTriangle.cachedChoice_eq originalCut).trans
      (ClippedTriangle.crossingChoice_first_negative first last ⟨a, b, c⟩
        aNegative bNonnegative cPositive.le (Or.inr cPositive))
  have childChoice : ClippedTriangle.cachedChoice childCut = some (0, false) :=
    (ClippedTriangle.cachedChoice_eq childCut).trans
      (ClippedTriangle.crossingChoice_first_negative first last ⟨m, b, c⟩
        middleNegative bNonnegative cPositive.le (Or.inr cPositive))
  rcases originalCut with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  change ClippedTriangle.classificationChoice branch = some (0, false) at originalChoice
  cases branch with
  | inl line => cases originalChoice
  | inr rest =>
    cases rest with
    | inl half => cases originalChoice
    | inr apex =>
      have originalSelection : (apex.1, apex.2.val) = (0, false) := Option.some.inj originalChoice
      have originalTurn : apex.1 = 0 := congrArg Prod.fst originalSelection
      have originalSide : apex.2.val = false := congrArg Prod.snd originalSelection
      have originalWhole : work.val.original = (⟨a, b, c⟩ : CoordinateTriangle) :=
        work.val.original_eq.trans ((congrArg (AffineCut.rotate (⟨a, b, c⟩ : CoordinateTriangle))
          originalTurn).trans (AffineCut.rotate_zero _))
      rcases childCut with ⟨childOriginal, childOriginalEq, childBranch, childBranchEq, childWork⟩
      cases childOriginalEq
      change ClippedTriangle.classificationChoice childBranch = some (0, false) at childChoice
      cases childBranch with
      | inl line => cases childChoice
      | inr rest =>
        cases rest with
        | inl half => cases childChoice
        | inr childApex =>
          have childSelection : (childApex.1, childApex.2.val) = (0, false) := Option.some.inj childChoice
          have childTurn : childApex.1 = 0 := congrArg Prod.fst childSelection
          have childSide : childApex.2.val = false := congrArg Prod.snd childSelection
          have childWhole : childWork.val.original = (⟨m, b, c⟩ : CoordinateTriangle) :=
            childWork.val.original_eq.trans ((congrArg (AffineCut.rotate (⟨m, b, c⟩ : CoordinateTriangle))
              childTurn).trans (AffineCut.rotate_zero _))
          have sameSide : childApex.2.val = apex.2.val := childSide.trans originalSide.symm
          have firstEq : childWork.val.original.first = Affine.line work.val.original.first
              (work.val.original.second - work.val.original.first) time := by rw [childWhole, originalWhole]
          have secondEq : childWork.val.original.second = work.val.original.second := by rw [childWhole, originalWhole]
          have thirdEq : childWork.val.original.third = work.val.original.third := by rw [childWhole, originalWhole]
          have cachedBefore : time ≤ work.val.fractions.1 := by
            let A := AffineCut.reading false first last a
            let B := AffineCut.reading false first last b
            let s := work.val.fractions.1
            have aReading : 0 < A := by
              have h := work.val.readings.1
              rw [originalSide, originalWhole] at h
              exact h
            have bReading : B ≤ 0 := by
              have h := work.val.readings.2.1
              rw [originalSide, originalWhole] at h
              exact h
            have mReading : 0 < AffineCut.reading false first last m := by
              have h := childWork.val.readings.1
              rw [childSide, childWhole] at h
              exact h
            have zero : A + s * (B - A) = 0 := by
              have fraction := congrArg Prod.fst work.val.fractions_eq
              change work.val.fractions.1 = AffineCut.fraction
                (AffineCut.reading apex.2.val first last work.val.original.first)
                (AffineCut.reading apex.2.val first last work.val.original.second) at fraction
              rw [originalWhole, originalSide] at fraction
              change s = AffineCut.fraction A B at fraction
              rw [fraction]
              exact AffineCut.fraction_zero aReading bReading
            have nonnegative : 0 ≤ A - time * (A - B) := by
              have h := mReading.le
              rw [AffineCut.reading_affine] at h
              have equal : A + time * (B - A) = A - time * (A - B) := by ring1
              rw [equal] at h
              exact h
            have timeBound : time * (A - B) ≤ A := Arithmetic.le_of_sub_nonneg_direct nonnegative
            have crossingEq : s * (A - B) = A := by
              calc
                _ = A - (A + s * (B - A)) := by ring1
                _ = A := by rw [zero]; ring1
            have denominatorPositive : 0 < A - B := Arithmetic.sub_pos_direct (bReading.trans_lt aReading)
            exact Arithmetic.le_of_mul_le_mul_right_direct (timeBound.trans_eq crossingEq.symm)
              denominatorPositive
          have aSign : AffineCut.level first last work.val.original.first < 0 := by
            rw [originalWhole]
            exact aNegative
          have bSign : 0 ≤ AffineCut.level first last work.val.original.second := by
            rw [originalWhole]
            exact bNonnegative
          have cSign : 0 < AffineCut.level first last work.val.original.third := by
            rw [originalWhole]
            exact cPositive
          have mSign : AffineCut.level first last (Affine.line work.val.original.first
              (work.val.original.second - work.val.original.first) time) < 0 := by
            rw [originalWhole]
            exact middleNegative
          have result := continuationReading_subdivide_first_crossing steps subdivide axis cut
            work.val childWork.val time originalSide sameSide firstEq secondEq thirdEq lower cachedBefore
            aSign bSign cSign mSign
          dsimp only at result
          rw [originalWhole] at result
          exact result

/-- Subdivision before a strict crossing preserves the reading when the third vertex is on the cut.

The original and second child independently retain the same edge crossing;
their closing boundary occurrences repeat the third vertex. The first child is
entirely in the opposite closed half, so its actual continuation is zero. -/
theorem continuationReading_subdivide_before_boundary
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c = 0)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) < 0) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let p := Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading false first last a)
    (AffineCut.reading false first last b))
  let childP := Affine.line m (b - m) (AffineCut.fraction (AffineCut.reading false first last m)
    (AffineCut.reading false first last b))
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [ClippedTriangle.reading_axis] at h
    cases axis with
    | x => rw [ClippedTriangle.level_x]; exact h
    | y => rw [ClippedTriangle.level_y]; exact h
  have aReading : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct aNegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have mReading : 0 < AffineCut.reading false first last m := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct middleNegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have bReading : AffineCut.reading false first last b ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct bPositive.le
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have cReading : AffineCut.reading false first last c = 0 := by
    rw [readingFalse, cZero]
    ring1
  have cNonnegative : 0 ≤ AffineCut.level first last c := cZero.symm.le
  have endOriginal := crossingPoint_at_endpoint first last a c false aReading cReading
  have endChild := crossingPoint_at_endpoint first last m c false mReading cReading
  have common := crossingPoint_subsegment first last a b false time aReading bReading mReading
  change childP = p at common
  have degenerate (point : Canonical) : continuationReading steps ⟨point, c, c⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have originalReading := continuationReading_first_negative steps axis cut a b c aNegative bPositive.le
    cNonnegative (Or.inl bPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨p, b, c⟩ + continuationReading steps ⟨p, c,
      Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading false first last a)
        (AffineCut.reading false first last c))⟩ at originalReading
  rw [endOriginal, degenerate] at originalReading
  have childReading := continuationReading_first_negative steps axis cut m b c middleNegative bPositive.le
    cNonnegative (Or.inl bPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ =
    continuationReading steps ⟨childP, b, c⟩ + continuationReading steps ⟨childP, c,
      Affine.line m (c - m) (AffineCut.fraction (AffineCut.reading false first last m)
        (AffineCut.reading false first last c))⟩ at childReading
  rw [endChild, degenerate, common] at childReading
  have firstZero : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head =>
        refine ⟨aReading.le, mReading.le, ?_⟩
        change 0 ≤ AffineCut.reading false first last c
        rw [cReading]
    | tail _ impossible => nomatch impossible
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [originalReading, firstZero, childReading]
  ring1

/-- Pre-crossing subdivision holds for all weakly selected opposite vertices.

The first vertex and subdividing point are strictly outside the positive
selected half; both other vertices may lie on its boundary. The original and
both children execute their own cuts and the same subsequent sequence. The
suffix subdivision law is needed only for the non-boundary fan refinement. -/
theorem continuationReading_subdivide_before_crossing_closed
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) < 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  by_cases cPositive : 0 < AffineCut.level first last c
  · exact continuationReading_subdivide_before_crossing steps subdivide axis cut a b c time
      aNegative bNonnegative cPositive middleNegative lower
  · have cZero : AffineCut.level first last c = 0 :=
      Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct cPositive) cNonnegative
    by_cases bPositive : 0 < AffineCut.level first last b
    · exact continuationReading_subdivide_before_boundary steps axis cut a b c time
        aNegative bPositive cZero middleNegative
    · have bZero : AffineCut.level first last b = 0 :=
        Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct bPositive) bNonnegative
      have readingFalse (point : Canonical) : AffineCut.reading false first last point =
          -AffineCut.level first last point := by
        have h := AffineCut.reading_opposite true first last point
        change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
        rw [ClippedTriangle.reading_axis] at h
        cases axis with
        | x => rw [ClippedTriangle.level_x]; exact h
        | y => rw [ClippedTriangle.level_y]; exact h
      have aBound : 0 ≤ AffineCut.reading false first last a := by
        rw [readingFalse]
        have h := Arithmetic.neg_le_neg_direct aNegative.le
        have z : -(0 : Rational) = 0 := by ring1
        rw [z] at h
        exact h
      have bBound : 0 ≤ AffineCut.reading false first last b := by
        rw [readingFalse, bZero]
        exact (show (0 : Rational) ≤ -0 by decide +kernel)
      have cBound : 0 ≤ AffineCut.reading false first last c := by
        rw [readingFalse, cZero]
        exact (show (0 : Rational) ≤ -0 by decide +kernel)
      have outside : AffineCut.InHalf (!true) first last ⟨a, b, c⟩ := ⟨aBound, bBound, cBound⟩
      exact continuationReading_subdivide_opposite steps axis cut true a b c time lower upper outside

/-- Subdivision at the actual crossing survives all later cuts when both other vertices are selected.

The split parameter is the original crossing fraction. The original and first
child are independently clipped, retaining their ordered quadrilateral fans;
the second child is in the selected half-plane. -/
theorem continuationReading_subdivide_at_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical)
    (outside : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (insideB : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (insideC : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c) :
    let t := AffineCut.fraction
      (AffineCut.reading false (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
      (AffineCut.reading false (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) t, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) t, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let t := AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last b)
  let p := Affine.line a (b - a) t
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have positive : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.sub_pos_direct outside
    have z : (0 : Rational) - AffineCut.level first last a = -AffineCut.level first last a := by ring1
    rw [z] at h
    exact h
  have opposite : AffineCut.reading false first last b ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct insideB
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have pzero : AffineCut.level first last p = 0 := by
    apply AffineCut.reading_zero (positive := false)
    change AffineCut.reading false first last (Affine.line a (b - a) t) = 0
    rw [AffineCut.reading_affine]
    exact AffineCut.fraction_zero positive opposite
  have pReading : AffineCut.reading false first last p = 0 := by
    rw [readingFalse, pzero]
    ring1
  have pPoint := crossingPoint_at_endpoint first last a p false positive pReading
  let q := Affine.line a (c - a)
    (AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last c))
  have original := continuationReading_first_negative steps axis cut a b c outside insideB insideC.le
    (Or.inr insideC)
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨p, b, c⟩ + continuationReading steps ⟨p, c, q⟩ at original
  have pNonnegative : 0 ≤ AffineCut.level first last p := by
    rw [pzero]
  have child := continuationReading_first_negative steps axis cut a p c outside pNonnegative insideC.le
    (Or.inr insideC)
  change continuationReading ((axis, cut, true) :: steps) ⟨a, p, c⟩ =
    continuationReading steps ⟨Affine.line a (p - a)
      (AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last p)), p, c⟩ +
    continuationReading steps ⟨Affine.line a (p - a)
      (AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last p)), c, q⟩ at child
  rw [pPoint] at child
  have second : continuationReading ((axis, cut, true) :: steps) ⟨p, b, c⟩ =
      continuationReading steps ⟨p, b, c⟩ := by
    apply continueCuts_inside
    intro item member
    cases member with
    | head =>
        refine ⟨?_, ?_, ?_⟩ <;> rw [readingTrue]
        · exact pNonnegative
        · exact insideB
        · exact insideC.le
    | tail _ impossible => nomatch impossible
  have zero : continuationReading steps ⟨p, p, c⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, p, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨p, b, c⟩
  rw [original, child, second, zero]
  ring1

/-- A subdivision point on the original cut preserves the actual continued reading.

The first vertex lies strictly outside the selected half, the second is weakly
inside and the third is strictly inside. The exact zero reading identifies the
supplied parameter with the independently computed original crossing fraction. -/
theorem continuationReading_subdivide_on_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) = 0) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let middle := Affine.line a (b - a) time
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [ClippedTriangle.reading_axis] at h
    cases axis with
    | x => rw [ClippedTriangle.level_x]; exact h
    | y => rw [ClippedTriangle.level_y]; exact h
  have aReading : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct aNegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have bReading : AffineCut.reading false first last b ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct bNonnegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have mReading : AffineCut.reading false first last middle = 0 := by
    rw [readingFalse, middleZero]
    ring1
  have parameter := crossing_parameter_of_zero first last a b false time aReading bReading mReading
  rw [parameter]
  exact continuationReading_subdivide_at_crossing steps axis cut a b c aNegative bNonnegative cPositive

/-- A subdivision on the cut preserves the reading when the third vertex is also on the cut.

The strictly selected second vertex supplies the original crossing. Both
children retain the actual boundary occurrences, and subsequent cuts are
executed independently without a suffix subdivision hypothesis. -/
theorem continuationReading_subdivide_on_boundary
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c = 0)
    (middleZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) = 0) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct aNegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have bReading : AffineCut.reading false first last b ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct bPositive.le
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have cReading : AffineCut.reading false first last c = 0 := by
    rw [readingFalse, cZero]
    ring1
  have mReading : AffineCut.reading false first last m = 0 := by
    rw [readingFalse, middleZero]
    ring1
  have parameter := crossing_parameter_of_zero first last a b false time aReading bReading mReading
  have endOriginal := crossingPoint_at_endpoint first last a c false aReading cReading
  have degenerate : continuationReading steps ⟨m, c, c⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have originalReading := continuationReading_first_negative steps axis cut a b c aNegative bPositive.le
    cZero.symm.le (Or.inl bPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨Affine.line a (b - a) (AffineCut.fraction
      (AffineCut.reading false first last a) (AffineCut.reading false first last b)), b, c⟩ +
    continuationReading steps ⟨Affine.line a (b - a) (AffineCut.fraction
      (AffineCut.reading false first last a) (AffineCut.reading false first last b)), c,
      Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading false first last a)
        (AffineCut.reading false first last c))⟩ at originalReading
  rw [← parameter, endOriginal, degenerate] at originalReading
  have firstZero : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head =>
        refine ⟨aReading.le, ?_, ?_⟩
        · change 0 ≤ AffineCut.reading false first last m
          rw [mReading]
        · change 0 ≤ AffineCut.reading false first last c
          rw [cReading]
    | tail _ impossible => nomatch impossible
  have secondInside : continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ =
      continuationReading steps ⟨m, b, c⟩ := by
    apply continueCuts_inside
    intro item member
    cases member with
    | head =>
        refine ⟨?_, ?_, ?_⟩ <;> rw [readingTrue]
        · exact middleZero.symm.le
        · exact bPositive.le
        · exact cZero.symm.le
    | tail _ impossible => nomatch impossible
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [originalReading, firstZero, secondInside]
  ring1

/-- Subdivision on the original cut holds for weakly selected opposite vertices.

The first vertex is strictly outside the positive selected half; both other
vertices may lie on its boundary. The exact original and child cut sequences
are retained, including all repeated boundary occurrences. -/
theorem continuationReading_subdivide_on_crossing_closed
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) = 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  by_cases cPositive : 0 < AffineCut.level first last c
  · exact continuationReading_subdivide_on_crossing steps axis cut a b c time
      aNegative bNonnegative cPositive middleZero
  · have cZero : AffineCut.level first last c = 0 :=
      Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct cPositive) cNonnegative
    by_cases bPositive : 0 < AffineCut.level first last b
    · exact continuationReading_subdivide_on_boundary steps axis cut a b c time
        aNegative bPositive cZero middleZero
    · have bZero : AffineCut.level first last b = 0 :=
        Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct bPositive) bNonnegative
      have readingFalse (point : Canonical) : AffineCut.reading false first last point =
          -AffineCut.level first last point := by
        have h := AffineCut.reading_opposite true first last point
        change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
        rw [ClippedTriangle.reading_axis] at h
        cases axis with
        | x => rw [ClippedTriangle.level_x]; exact h
        | y => rw [ClippedTriangle.level_y]; exact h
      have aBound : 0 ≤ AffineCut.reading false first last a := by
        rw [readingFalse]
        have h := Arithmetic.neg_le_neg_direct aNegative.le
        have z : -(0 : Rational) = 0 := by ring1
        rw [z] at h
        exact h
      have bBound : 0 ≤ AffineCut.reading false first last b := by
        rw [readingFalse, bZero]
        exact (show (0 : Rational) ≤ -0 by decide +kernel)
      have cBound : 0 ≤ AffineCut.reading false first last c := by
        rw [readingFalse, cZero]
        exact (show (0 : Rational) ≤ -0 by decide +kernel)
      have outside : AffineCut.InHalf (!true) first last ⟨a, b, c⟩ := ⟨aBound, bBound, cBound⟩
      exact continuationReading_subdivide_opposite steps axis cut true a b c time lower upper outside

/-- Subdivision through the original crossing preserves the independently cut fan reading.

The first vertex is strictly outside the positive selected half, the other two
are weakly inside, and the subdivision point is in the opposite closed half.
The same later cuts are executed on the original and both children. -/
theorem continuationReading_subdivide_through_crossing_closed
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleNonpositive : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) ≤ 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let value := AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
    (Affine.line a (b - a) time)
  by_cases middleNegative : value < 0
  · exact continuationReading_subdivide_before_crossing_closed steps subdivide axis cut a b c time
      aNegative bNonnegative cNonnegative middleNegative lower upper
  · have middleZero : value = 0 :=
      Basic.le_antisymm _ _ middleNonpositive (Arithmetic.le_of_not_gt_direct middleNegative)
    exact continuationReading_subdivide_on_crossing_closed steps axis cut a b c time
      aNegative bNonnegative cNonnegative middleZero lower upper

/-- A split strictly past the crossing preserves the independently cut fan reading.

The first vertex is strictly outside the positive selected half; the second
and split vertices are strictly inside and the third is weakly inside. The
same suffix subdivision law is applied at the bounded point between the
original crossing and its original second vertex. -/
theorem continuationReading_subdivide_after_crossing_strict
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middlePositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time)) (upper : time ≤ 1) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last b)
  let p := Affine.line a (b - a) s
  let q := Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading false first last a)
    (AffineCut.reading false first last c))
  let k := (time - s) / (1 - s)
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct aNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have bReading : AffineCut.reading false first last b < 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct bPositive
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have mReading : AffineCut.reading false first last m < 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct middlePositive
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have bounded := split_after_crossing_parameter first last a b false time aReading bReading mReading upper
  change 0 ≤ k ∧ k ≤ 1 ∧ m = Affine.line p (b - p) k at bounded
  have common := crossing_after_subdivision first last a b false time aReading bReading mReading
  change Affine.line a (m - a) (AffineCut.fraction (AffineCut.reading false first last a)
    (AffineCut.reading false first last m)) = p at common
  have originalReading := continuationReading_first_negative steps axis cut a b c aNegative bPositive.le
    cNonnegative (Or.inl bPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨p, b, c⟩ + continuationReading steps ⟨p, c, q⟩ at originalReading
  have childReading := continuationReading_first_negative steps axis cut a m c aNegative middlePositive.le
    cNonnegative (Or.inl middlePositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
    continuationReading steps ⟨Affine.line a (m - a) (AffineCut.fraction
      (AffineCut.reading false first last a) (AffineCut.reading false first last m)), m, c⟩ +
    continuationReading steps ⟨Affine.line a (m - a) (AffineCut.fraction
      (AffineCut.reading false first last a) (AffineCut.reading false first last m)), c, q⟩ at childReading
  rw [common] at childReading
  have secondInside : continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ =
      continuationReading steps ⟨m, b, c⟩ := by
    apply continueCuts_inside
    intro item member
    cases member with
    | head =>
        refine ⟨?_, ?_, ?_⟩ <;> rw [readingTrue]
        · exact middlePositive.le
        · exact bPositive.le
        · exact cNonnegative
    | tail _ impossible => nomatch impossible
  have split := subdivide p b c k bounded.1 bounded.2.1
  rw [← bounded.2.2] at split
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [originalReading, childReading, secondInside, split]
  ring1

/-- A split in the selected half preserves the independently cut fan reading.

The original first vertex is strictly outside, the third is weakly selected,
and the bounded split is strictly selected. Convexity forces the original
second vertex to be strictly selected as well. -/
theorem continuationReading_subdivide_after_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (cNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middlePositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time)) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [ClippedTriangle.reading_axis] at h
    cases axis with
    | x => rw [ClippedTriangle.level_x]; exact h
    | y => rw [ClippedTriangle.level_y]; exact h
  have bPositive : 0 < AffineCut.level first last b := by
    apply Arithmetic.lt_of_not_ge_direct
    intro bNonpositive
    have aBound : 0 ≤ AffineCut.reading false first last a := by
      rw [readingFalse]
      have h := Arithmetic.neg_le_neg_direct aNegative.le
      have zero : -(0 : Rational) = 0 := by ring1
      rw [zero] at h
      exact h
    have bBound : 0 ≤ AffineCut.reading false first last b := by
      rw [readingFalse]
      have h := Arithmetic.neg_le_neg_direct bNonpositive
      have zero : -(0 : Rational) = 0 := by ring1
      rw [zero] at h
      exact h
    have middleBound := segment_in_half false first last a b time aBound bBound lower upper
    rw [readingFalse] at middleBound
    have negative := Arithmetic.neg_lt_neg_direct middlePositive
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at negative
    exact negative.2 middleBound
  exact continuationReading_subdivide_after_crossing_strict steps subdivide axis cut a b c time
    aNegative bPositive cNonnegative middlePositive upper

/-- Every bounded split of the first edge preserves the actual continued reading in the first-negative case.

The first vertex is strictly outside the positive selected half and the other
vertices are weakly inside. The original triangle and both children execute
their own axis cut and the same later cut sequence. -/
theorem continuationReading_subdivide_first_negative
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let value := AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
    (Affine.line a (b - a) time)
  by_cases middleNonpositive : value ≤ 0
  · exact continuationReading_subdivide_through_crossing_closed steps subdivide axis cut a b c time
      aNegative bNonnegative cNonnegative middleNonpositive lower upper
  · have middlePositive : 0 < value := Arithmetic.lt_of_not_ge_direct middleNonpositive
    exact continuationReading_subdivide_after_crossing steps subdivide axis cut a b c time
      aNegative cNonnegative middlePositive lower upper

/-- A suffix subdivision law conserves the two independently selected halves of one cut. -/
private theorem continuationReading_halves
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (triangle : CoordinateTriangle) :
    continuationReading steps triangle =
      continuationReading ((axis, cut, true) :: steps) triangle +
        continuationReading ((axis, cut, false) :: steps) triangle := by
  have zero := continuationDefect_of_edgeSubdivision steps axis cut true (cutAll axis cut [triangle]) subdivide
  change continuationReading steps triangle - continuationReading ((axis, cut, true) :: steps) triangle -
    continuationReading ((axis, cut, false) :: steps) triangle = 0 at zero
  calc
    _ = (continuationReading steps triangle - continuationReading ((axis, cut, true) :: steps) triangle -
      continuationReading ((axis, cut, false) :: steps) triangle) +
      continuationReading ((axis, cut, true) :: steps) triangle +
      continuationReading ((axis, cut, false) :: steps) triangle := by ring1
    _ = _ := by rw [zero]; ring1

/-- Suffix conservation transfers a subdivision from the positive half to the opposite half. -/
private theorem continuationReading_subdivide_false_of_true
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, false) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, false) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let m := Affine.line a (b - a) time
  have whole := continuationReading_halves steps subdivide axis cut ⟨a, b, c⟩
  have first := continuationReading_halves steps subdivide axis cut ⟨a, m, c⟩
  have second := continuationReading_halves steps subdivide axis cut ⟨m, b, c⟩
  have originalFalse : continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ =
      continuationReading steps ⟨a, b, c⟩ - continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ := by
    rw [whole]
    ring1
  have firstFalse : continuationReading ((axis, cut, false) :: steps) ⟨a, m, c⟩ =
      continuationReading steps ⟨a, m, c⟩ - continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ := by
    rw [first]
    ring1
  have secondFalse : continuationReading ((axis, cut, false) :: steps) ⟨m, b, c⟩ =
      continuationReading steps ⟨m, b, c⟩ - continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [second]
    ring1
  have suffix := subdivide a b c time lower upper
  change continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, false) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, false) :: steps) ⟨m, b, c⟩
  rw [originalFalse, firstFalse, secondFalse, suffix, positive]
  ring1

/-- Suffix conservation transfers a subdivision from the opposite half to the positive half. -/
private theorem continuationReading_subdivide_true_of_false
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (negative : continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, false) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, false) :: steps) ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let m := Affine.line a (b - a) time
  have whole := continuationReading_halves steps subdivide axis cut ⟨a, b, c⟩
  have first := continuationReading_halves steps subdivide axis cut ⟨a, m, c⟩
  have second := continuationReading_halves steps subdivide axis cut ⟨m, b, c⟩
  have originalFalse : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading steps ⟨a, b, c⟩ - continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ := by
    rw [whole]
    ring1
  have firstFalse : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
      continuationReading steps ⟨a, m, c⟩ - continuationReading ((axis, cut, false) :: steps) ⟨a, m, c⟩ := by
    rw [first]
    ring1
  have secondFalse : continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ =
      continuationReading steps ⟨m, b, c⟩ - continuationReading ((axis, cut, false) :: steps) ⟨m, b, c⟩ := by
    rw [second]
    ring1
  have suffix := subdivide a b c time lower upper
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [originalFalse, firstFalse, secondFalse, suffix, negative]
  ring1

/-- Every bounded split in the first-negative case preserves either selected half.

The suffix subdivision induction hypothesis supplies conservation between the
actual selected and discarded fans. The positive-half comparison then yields
the independently executed opposite-half comparison without identifying fans. -/
theorem continuationReading_subdivide_first_negative_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNonnegative : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  cases side with
  | true =>
      exact continuationReading_subdivide_first_negative steps subdivide axis cut a b c time
        aNegative bNonnegative cNonnegative lower upper
  | false =>
      apply continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper
      exact continuationReading_subdivide_first_negative steps subdivide axis cut a b c time
        aNegative bNonnegative cNonnegative lower upper

/-- A positive-apex triangle retains its cut reading when the split is strictly past the cut.

Both original and first child have their own positive-apex crossing caches;
the second child lies in the opposite half. The same actual suffix is applied
to each selected fan. -/
theorem continuationReading_positive_after_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) < 0) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let p := Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading true first last a)
    (AffineCut.reading true first last b))
  let childP := Affine.line a (m - a) (AffineCut.fraction (AffineCut.reading true first last a)
    (AffineCut.reading true first last m))
  let q := Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading true first last a)
    (AffineCut.reading true first last c))
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have mReading : AffineCut.reading true first last m < 0 := by rw [readingTrue]; exact middleNegative
  have same := crossing_after_subdivision first last a b true time aReading bReading mReading
  change childP = p at same
  have original := continuationReading_first_positive steps axis cut a b c aPositive bNegative cNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨a, p, q⟩ at original
  have child := continuationReading_first_positive steps axis cut a m c aPositive middleNegative cNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
    continuationReading steps ⟨a, childP, q⟩ at child
  rw [same] at child
  have negativeBound (point : Canonical) (negative : AffineCut.level first last point < 0) :
      0 ≤ AffineCut.reading false first last point := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct negative.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have secondZero : continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head => exact ⟨negativeBound m middleNegative, negativeBound b bNegative, negativeBound c cNegative⟩
    | tail _ impossible => nomatch impossible
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [original, child, secondZero]
  ring1

/-- A positive-apex triangle preserves subdivision while the split remains strictly selected.

The independently cut original and children retain their original crossing
fractions. Two bounded suffix subdivisions compare their actual selected fans;
the second crossing is located between the original crossing points. -/
theorem continuationReading_positive_before_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (middlePositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time)) (lower : 0 ≤ time) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading true first last a) (AffineCut.reading true first last b)
  let p := Affine.line a (b - a) s
  let q := Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading true first last a)
    (AffineCut.reading true first last c))
  let u := AffineCut.fraction (AffineCut.reading true first last m) (AffineCut.reading true first last c)
  let r := Affine.line m (c - m) u
  let k := time / s
  let j := (time * (1 - u)) / s
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have cReading : AffineCut.reading true first last c < 0 := by rw [readingTrue]; exact cNegative
  have mReading : 0 < AffineCut.reading true first last m := by rw [readingTrue]; exact middlePositive
  have firstBound := split_before_crossing_parameter first last a b true time aReading bReading.le mReading lower
  change 0 ≤ k ∧ k ≤ 1 ∧ m = Affine.line a (p - a) k at firstBound
  have sPositive := (AffineCut.fraction_bounds aReading bReading.le).1
  have before : time ≤ s := by
    have product := Arithmetic.mul_le_mul_of_nonneg_right_direct firstBound.2.1 sPositive.le
    have cancel : k * s = time := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ sPositive.ne'
    rw [cancel] at product
    exact product.trans_eq (by ring1)
  have crossingBound := childCrossing_between_originals first last a b c true time aReading bReading.le
    cReading.le lower before mReading
  change 0 ≤ j ∧ j ≤ 1 ∧ r = Affine.line q (p - q) j at crossingBound
  have reverseLower : 0 ≤ 1 - j := Arithmetic.sub_nonneg_direct crossingBound.2.1
  have reverseUpper : 1 - j ≤ 1 := by
    exact (Arithmetic.sub_le_sub_left_direct crossingBound.1 1).trans_eq (by ring1)
  have reversePoint : r = Affine.line p (q - p) (1 - j) := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - j) = j := by ring1
    rw [double]
    exact crossingBound.2.2
  have original := continuationReading_first_positive steps axis cut a b c aPositive bNegative cNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨a, p, q⟩ at original
  have child := continuationReading_first_positive steps axis cut m b c middlePositive bNegative cNegative
  have sameFirst := crossingPoint_subsegment first last a b true time aReading bReading.le mReading
  change Affine.line m (b - m) (AffineCut.fraction (AffineCut.reading true first last m)
    (AffineCut.reading true first last b)) = p at sameFirst
  change continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ =
    continuationReading steps ⟨m, Affine.line m (b - m) (AffineCut.fraction
      (AffineCut.reading true first last m) (AffineCut.reading true first last b)), r⟩ at child
  rw [sameFirst] at child
  have firstChild := continuationReading_first_negative steps axis cut c a m cNegative aPositive.le
    middlePositive.le (Or.inl aPositive)
  have reverseQ := crossingPoint_reverse first last a c true aReading cReading
  have reverseR := crossingPoint_reverse first last m c true mReading cReading
  rw [Bool.not_true] at reverseQ reverseR
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, m⟩ =
    continuationReading steps ⟨Affine.line c (a - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last a)), a, m⟩ +
    continuationReading steps ⟨Affine.line c (a - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last a)), m,
      Affine.line c (m - c) (AffineCut.fraction (AffineCut.reading false first last c)
        (AffineCut.reading false first last m))⟩ at firstChild
  rw [← reverseQ, ← reverseR] at firstChild
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, m⟩ =
    continuationReading steps ⟨q, a, m⟩ + continuationReading steps ⟨q, m, r⟩ at firstChild
  have rotateTwo (x y z : Canonical) :
      continuationReading steps ⟨z, x, y⟩ = continuationReading steps ⟨x, y, z⟩ := by
    exact (continuationReading_rotate_one steps ⟨y, z, x⟩).trans
      (continuationReading_rotate_one steps ⟨x, y, z⟩)
  rw [rotateTwo a m q, rotateTwo m r q] at firstChild
  have firstReading : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
      continuationReading steps ⟨a, m, q⟩ + continuationReading steps ⟨m, r, q⟩ := by
    have turn1 := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, m, c⟩
    have turn2 := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, c, a⟩
    exact (turn2.trans turn1).symm.trans firstChild
  have splitFirst := subdivide a p q k firstBound.1 firstBound.2.1
  rw [← firstBound.2.2] at splitFirst
  have splitSecond := subdivide p q m (1 - j) reverseLower reverseUpper
  rw [← reversePoint] at splitSecond
  have rotation := continuationReading_rotate_one steps ⟨m, p, q⟩
  have firstRotation := continuationReading_rotate_one steps ⟨m, p, r⟩
  have secondRotation := continuationReading_rotate_one steps ⟨m, r, q⟩
  rw [rotation, firstRotation, secondRotation] at splitSecond
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [original, firstReading, child, splitFirst, splitSecond]
  ring1

/-- A positive-apex triangle retains its cut reading when the split lies on the cut.

The original and first child retain their own crossing occurrences. The
closing child fan has a repeated boundary vertex, while the second child lies
in the opposite closed half. -/
theorem continuationReading_positive_on_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (middleZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) = 0) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let q := Affine.line a (c - a) (AffineCut.fraction (AffineCut.reading true first last a)
    (AffineCut.reading true first last c))
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have cReading : AffineCut.reading true first last c < 0 := by rw [readingTrue]; exact cNegative
  have cOpposite : 0 < AffineCut.reading false first last c := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct cNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have mReading : AffineCut.reading true first last m = 0 := by rw [readingTrue, middleZero]
  have mOpposite : AffineCut.reading false first last m = 0 := by
    rw [readingFalse, middleZero]
    ring1
  have parameter := crossing_parameter_of_zero first last a b true time aReading bReading.le mReading
  have reverseQ := crossingPoint_reverse first last a c true aReading cReading
  rw [Bool.not_true] at reverseQ
  have endM := crossingPoint_at_endpoint first last c m false cOpposite mOpposite
  have original := continuationReading_first_positive steps axis cut a b c aPositive bNegative cNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨a, Affine.line a (b - a) (AffineCut.fraction
      (AffineCut.reading true first last a) (AffineCut.reading true first last b)), q⟩ at original
  rw [← parameter] at original
  have child := continuationReading_first_negative steps axis cut c a m cNegative aPositive.le
    middleZero.symm.le (Or.inl aPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, m⟩ =
    continuationReading steps ⟨Affine.line c (a - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last a)), a, m⟩ +
    continuationReading steps ⟨Affine.line c (a - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last a)), m,
      Affine.line c (m - c) (AffineCut.fraction (AffineCut.reading false first last c)
        (AffineCut.reading false first last m))⟩ at child
  rw [← reverseQ, endM] at child
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, m⟩ =
    continuationReading steps ⟨q, a, m⟩ + continuationReading steps ⟨q, m, m⟩ at child
  have degenerate : continuationReading steps ⟨q, m, m⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [degenerate] at child
  have rotateTwo : continuationReading steps ⟨q, a, m⟩ = continuationReading steps ⟨a, m, q⟩ :=
    (continuationReading_rotate_one steps ⟨m, q, a⟩).trans
      (continuationReading_rotate_one steps ⟨a, m, q⟩)
  rw [rotateTwo] at child
  have firstReading : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
      continuationReading steps ⟨a, m, q⟩ + 0 := by
    have turn1 := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, m, c⟩
    have turn2 := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, c, a⟩
    exact (turn2.trans turn1).symm.trans child
  have negativeBound (point : Canonical) (negative : AffineCut.level first last point < 0) :
      0 ≤ AffineCut.reading false first last point := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct negative.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have secondZero : continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head =>
        refine ⟨?_, negativeBound b bNegative, negativeBound c cNegative⟩
        change 0 ≤ AffineCut.reading false first last m
        rw [mOpposite]
    | tail _ impossible => nomatch impossible
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [original, firstReading, secondZero]
  ring1

/-- Every bounded split of a strict positive-apex crossing preserves either selected half.

The first vertex has positive cut level and the other two have negative cut
levels. The original and both children execute independent cuts followed by
the same suffix, whose subdivision law is the induction hypothesis. -/
theorem continuationReading_subdivide_first_positive_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let value := AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
    (Affine.line a (b - a) time)
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
    by_cases middlePositive : 0 < value
    · exact continuationReading_positive_before_crossing steps subdivide axis cut a b c time
        aPositive bNegative cNegative middlePositive lower
    · by_cases middleNegative : value < 0
      · exact continuationReading_positive_after_crossing steps axis cut a b c time
          aPositive bNegative cNegative middleNegative
      · have middleZero : value = 0 := Basic.le_antisymm _ _
          (Arithmetic.le_of_not_gt_direct middlePositive) (Arithmetic.le_of_not_gt_direct middleNegative)
        exact continuationReading_positive_on_crossing steps axis cut a b c time
          aPositive bNegative cNegative middleZero
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time
        lower upper positive

/-- Subdivision of the edge opposite a positive apex preserves either cut half.

The two endpoints lie strictly in the opposite half. The actual original and
child crossings give the bounded split of the
original selected fan used by the suffix induction hypothesis. -/
theorem continuationReading_subdivide_opposite_positive_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨b, c, a⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨b, Affine.line b (c - b) time, a⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line b (c - b) time, c, a⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line b (c - b) time
  let s := AffineCut.fraction (AffineCut.reading true first last a) (AffineCut.reading true first last b)
  let v := AffineCut.fraction (AffineCut.reading true first last a) (AffineCut.reading true first last c)
  let p := Affine.line a (b - a) s
  let q := Affine.line a (c - a) v
  let r := Affine.line a (m - a) (AffineCut.fraction (AffineCut.reading true first last a)
    (AffineCut.reading true first last m))
  let k := s * time / (v * (1 - time) + s * time)
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b ≤ 0 := by rw [readingTrue]; exact bNegative.le
  have cReading : AffineCut.reading true first last c ≤ 0 := by rw [readingTrue]; exact cNegative.le
  have middleNegative : AffineCut.level first last m < 0 := by
    rw [← readingTrue]
    change AffineCut.reading true first last (Affine.line b (c - b) time) < 0
    rw [AffineCut.reading_affine, readingTrue, readingTrue]
    by_cases atStart : time = 0
    · rw [atStart]
      have equal : AffineCut.level first last b + 0 *
          (AffineCut.level first last c - AffineCut.level first last b) =
            AffineCut.level first last b := by ring1
      rw [equal]
      exact bNegative
    · have timePositive : 0 < time :=
        ⟨lower, fun reverse => atStart (Basic.le_antisymm time 0 reverse lower)⟩
      have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
      have leftBound : (1 - time) * AffineCut.level first last b ≤ 0 := by
        have h := Arithmetic.mul_le_mul_of_nonneg_left_direct bNegative.le remaining
        exact h.trans_eq (by ring1)
      have rightStrict := Arithmetic.mul_neg_of_pos_of_neg_direct timePositive cNegative
      have sumStrict := (Arithmetic.add_lt_add_left_direct rightStrict
        ((1 - time) * AffineCut.level first last b)).trans_le
          (Arithmetic.add_le_add_right_direct leftBound 0)
      have equal : AffineCut.level first last b + time *
          (AffineCut.level first last c - AffineCut.level first last b) =
            (1 - time) * AffineCut.level first last b + time * AffineCut.level first last c := by ring1
      rw [equal]
      exact sumStrict.trans_eq (by ring1)
  have bound := oppositeEdgeCrossing_between_originals first last a b c true time aReading bReading
    cReading lower upper
  change 0 ≤ k ∧ k ≤ 1 ∧ r = Affine.line p (q - p) k at bound
  have original := continuationReading_first_positive steps axis cut a b c aPositive bNegative cNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨a, p, q⟩ at original
  have firstChild := continuationReading_first_positive steps axis cut a b m aPositive bNegative middleNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, m⟩ =
    continuationReading steps ⟨a, p, r⟩ at firstChild
  have secondChild := continuationReading_first_positive steps axis cut a m c aPositive middleNegative cNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
    continuationReading steps ⟨a, r, q⟩ at secondChild
  have fan := subdivide p q a k bound.1 bound.2.1
  rw [← bound.2.2] at fan
  have turn := continuationReading_rotate_one steps ⟨a, p, q⟩
  have turnFirst := continuationReading_rotate_one steps ⟨a, p, r⟩
  have turnSecond := continuationReading_rotate_one steps ⟨a, r, q⟩
  rw [turn, turnFirst, turnSecond] at fan
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨b, m, a⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, c, a⟩ := by
    rw [continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩,
      continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, m⟩,
      continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, m, c⟩,
      original, firstChild, secondChild]
    exact fan
  cases side with
  | true => exact positive
  | false => exact continuationReading_subdivide_false_of_true steps subdivide axis cut b c a time lower upper positive

/-- Subdivision of the edge opposite a negative apex preserves either cut half.

The two endpoints lie strictly in the opposite half. The actual original and
child crossings give the bounded split of the
original selected fan used by the suffix induction hypothesis. -/
theorem continuationReading_subdivide_opposite_negative_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨b, c, a⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨b, Affine.line b (c - b) time, a⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line b (c - b) time, c, a⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line b (c - b) time
  let s := AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last b)
  let v := AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last c)
  let p := Affine.line a (b - a) s
  let q := Affine.line a (c - a) v
  let r := Affine.line a (m - a) (AffineCut.fraction (AffineCut.reading false first last a)
    (AffineCut.reading false first last m))
  let k := s * time / (v * (1 - time) + s * time)
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [ClippedTriangle.reading_axis] at h
    cases axis with
    | x => rw [ClippedTriangle.level_x]; exact h
    | y => rw [ClippedTriangle.level_y]; exact h
  have aReading : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct aNegative
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have bReadingStrict : AffineCut.reading false first last b < 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct bPositive
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have cReadingStrict : AffineCut.reading false first last c < 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct cPositive
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have middleReading : AffineCut.reading false first last m < 0 := by
    change AffineCut.reading false first last (Affine.line b (c - b) time) < 0
    rw [AffineCut.reading_affine]
    by_cases atStart : time = 0
    · rw [atStart]
      have equal : AffineCut.reading false first last b + 0 *
          (AffineCut.reading false first last c - AffineCut.reading false first last b) =
            AffineCut.reading false first last b := by ring1
      rw [equal]
      exact bReadingStrict
    · have timePositive : 0 < time :=
        ⟨lower, fun reverse => atStart (Basic.le_antisymm time 0 reverse lower)⟩
      have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
      have leftBound : (1 - time) * AffineCut.reading false first last b ≤ 0 := by
        have h := Arithmetic.mul_le_mul_of_nonneg_left_direct bReadingStrict.le remaining
        exact h.trans_eq (by ring1)
      have rightStrict := Arithmetic.mul_neg_of_pos_of_neg_direct timePositive cReadingStrict
      have sumStrict := (Arithmetic.add_lt_add_left_direct rightStrict
        ((1 - time) * AffineCut.reading false first last b)).trans_le
          (Arithmetic.add_le_add_right_direct leftBound 0)
      have equal : AffineCut.reading false first last b + time *
          (AffineCut.reading false first last c - AffineCut.reading false first last b) =
            (1 - time) * AffineCut.reading false first last b + time *
              AffineCut.reading false first last c := by ring1
      rw [equal]
      exact sumStrict.trans_eq (by ring1)
  have middlePositive : 0 < AffineCut.level first last m := by
    rw [readingFalse] at middleReading
    have h := Arithmetic.neg_lt_neg_direct middleReading
    have z : -(0 : Rational) = 0 := by ring1
    rw [z, neg_neg] at h
    exact h
  have bound := oppositeEdgeCrossing_between_originals first last a b c false time aReading bReadingStrict.le
    cReadingStrict.le lower upper
  change 0 ≤ k ∧ k ≤ 1 ∧ r = Affine.line p (q - p) k at bound
  have original := continuationReading_first_negative_small steps axis cut a b c aNegative
    bPositive.le cPositive.le (Or.inl bPositive)
  change continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨a, p, q⟩ at original
  have firstChild := continuationReading_first_negative_small steps axis cut a b m aNegative
    bPositive.le middlePositive.le (Or.inl bPositive)
  change continuationReading ((axis, cut, false) :: steps) ⟨a, b, m⟩ =
    continuationReading steps ⟨a, p, r⟩ at firstChild
  have secondChild := continuationReading_first_negative_small steps axis cut a m c aNegative
    middlePositive.le cPositive.le (Or.inl middlePositive)
  change continuationReading ((axis, cut, false) :: steps) ⟨a, m, c⟩ =
    continuationReading steps ⟨a, r, q⟩ at secondChild
  have fan := subdivide p q a k bound.1 bound.2.1
  rw [← bound.2.2] at fan
  have turn := continuationReading_rotate_one steps ⟨a, p, q⟩
  have turnFirst := continuationReading_rotate_one steps ⟨a, p, r⟩
  have turnSecond := continuationReading_rotate_one steps ⟨a, r, q⟩
  rw [turn, turnFirst, turnSecond] at fan
  have negative : continuationReading ((axis, cut, false) :: steps) ⟨b, c, a⟩ =
      continuationReading ((axis, cut, false) :: steps) ⟨b, m, a⟩ +
        continuationReading ((axis, cut, false) :: steps) ⟨m, c, a⟩ := by
    rw [continuationReading_rotate_one ((axis, cut, false) :: steps) ⟨a, b, c⟩,
      continuationReading_rotate_one ((axis, cut, false) :: steps) ⟨a, b, m⟩,
      continuationReading_rotate_one ((axis, cut, false) :: steps) ⟨a, m, c⟩,
      original, firstChild, secondChild]
    exact fan
  cases side with
  | false => exact negative
  | true => exact continuationReading_subdivide_true_of_false steps subdivide axis cut b c a time lower upper negative

/-- A crossing edge split on its positive side preserves the actual cut fans.

The first and third vertices are positive and the second is negative. The
original and second child retain their independent crossing caches; the first
child is contained. The suffix subdivision law compares their fans through a
bounded common diagonal point. -/
theorem continuationReading_mixed_positive_before
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middlePositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time)) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading true first last a) (AffineCut.reading true first last b)
  let p := Affine.line a (b - a) s
  let u := AffineCut.fraction (AffineCut.reading false first last b) (AffineCut.reading false first last c)
  let q := Affine.line b (c - b) u
  let k := time / s
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [ClippedTriangle.reading_axis] at h
    cases axis with
    | x => rw [ClippedTriangle.level_x]; exact h
    | y => rw [ClippedTriangle.level_y]; exact h
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have mReading : 0 < AffineCut.reading true first last m := by rw [readingTrue]; exact middlePositive
  have bFalse : 0 < AffineCut.reading false first last b := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct bNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have cFalse : AffineCut.reading false first last c ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct cPositive.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have ubounds := AffineCut.fraction_bounds bFalse cFalse
  have mbound := split_before_crossing_parameter first last a b true time aReading bReading.le mReading lower
  change 0 ≤ k ∧ k ≤ 1 ∧ m = Affine.line a (p - a) k at mbound
  obtain ⟨x, y, xLower, xUpper, yLower, yUpper, common⟩ :=
    truncatedTriangle_diagonal_point a b c u time ubounds.1.le ubounds.2 lower upper
  change Affine.line q (a - q) x = Affine.line c (m - c) y at common
  have flip := continuationReading_diagonal_flip_of_subdivision steps subdivide q c a m x y
    xLower xUpper yLower yUpper common
  have split := subdivide a p q k mbound.1 mbound.2.1
  rw [← mbound.2.2] at split
  have turn1 := continuationReading_rotate_one steps ⟨q, a, p⟩
  have turn2 := continuationReading_rotate_one steps ⟨q, a, m⟩
  have turn3 := continuationReading_rotate_one steps ⟨q, m, p⟩
  rw [turn1, turn2, turn3] at split
  have original := continuationReading_first_negative steps axis cut b c a bNegative cPositive.le
    aPositive.le (Or.inl cPositive)
  have reverseP := crossingPoint_reverse first last a b true aReading bReading
  rw [Bool.not_true] at reverseP
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨q, c, a⟩ + continuationReading steps ⟨q, a,
      Affine.line b (a - b) (AffineCut.fraction (AffineCut.reading false first last b)
        (AffineCut.reading false first last a))⟩ at original
  rw [← reverseP] at original
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨q, c, a⟩ + continuationReading steps ⟨q, a, p⟩ at original
  have child := continuationReading_first_negative steps axis cut b c m bNegative cPositive.le
    middlePositive.le (Or.inl cPositive)
  have same := crossingPoint_subsegment first last a b true time aReading bReading.le mReading
  have reverseChild := crossingPoint_reverse first last m b true mReading bReading
  rw [Bool.not_true] at reverseChild
  change Affine.line m (b - m) (AffineCut.fraction (AffineCut.reading true first last m)
    (AffineCut.reading true first last b)) = p at same
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, m⟩ =
    continuationReading steps ⟨q, c, m⟩ + continuationReading steps ⟨q, m,
      Affine.line b (m - b) (AffineCut.fraction (AffineCut.reading false first last b)
        (AffineCut.reading false first last m))⟩ at child
  rw [← reverseChild, same] at child
  have firstChild : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
      continuationReading steps ⟨a, m, c⟩ := by
    change CoordinateFan.areaSum (continueCuts ((axis, cut, true) :: steps) [⟨a, m, c⟩]) = _
    rw [continueCuts_inside steps axis cut true [⟨a, m, c⟩] (by
      intro item member
      cases member with
      | head => exact ⟨aPositive.le, middlePositive.le, cPositive.le⟩
      | tail _ impossible => nomatch impossible)]
    rfl
  have originalRotation := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩
  have childRotation := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩
  have cyclic := (continuationReading_rotate_one steps ⟨m, c, a⟩).trans
    (continuationReading_rotate_one steps ⟨a, m, c⟩)
  rw [cyclic] at flip
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩
  rw [← originalRotation, ← childRotation, original, firstChild, child, split]
  calc
    _ = (continuationReading steps ⟨q, c, a⟩ + continuationReading steps ⟨q, a, m⟩) +
        continuationReading steps ⟨q, m, p⟩ := by ring1
    _ = _ := by rw [flip]; ring1

/-- Either selected side preserves a mixed crossing split before the cut.

The first and third vertices and the split point are strictly positive, and
the second vertex is strictly negative. The suffix law applies to every
triangle generated by the independently executed cuts. -/
theorem continuationReading_mixed_positive_before_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middlePositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time)) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  have positive := continuationReading_mixed_positive_before steps subdivide axis cut a b c time
    aPositive bNegative cPositive middlePositive lower upper
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time
        lower upper positive

/-- A mixed crossing split on the cut preserves the independently cut fans.

The first and third vertices are positive and the second is negative. The
boundary child retains its repeated crossing occurrence, and the two original
diagonals meet at a bounded point before the same suffix is applied. -/
theorem continuationReading_mixed_positive_on_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) = 0) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let u := AffineCut.fraction (AffineCut.reading false first last b) (AffineCut.reading false first last c)
  let q := Affine.line b (c - b) u
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have bFalse : 0 < AffineCut.reading false first last b := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct bNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have cFalse : AffineCut.reading false first last c ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct cPositive.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have mReading : AffineCut.reading true first last m = 0 := by rw [readingTrue, middleZero]
  have mFalse : AffineCut.reading false first last m = 0 := by rw [readingFalse, middleZero]; ring1
  have parameter := crossing_parameter_of_zero first last a b true time aReading bReading.le mReading
  have reverseP := crossingPoint_reverse first last a b true aReading bReading
  rw [Bool.not_true] at reverseP
  have pEqual : Affine.line b (a - b) (AffineCut.fraction (AffineCut.reading false first last b)
      (AffineCut.reading false first last a)) = m := by
    rw [← reverseP, ← parameter]
  have endpoint := crossingPoint_at_endpoint first last b m false bFalse mFalse
  have uBounds := AffineCut.fraction_bounds bFalse cFalse
  obtain ⟨x, y, xLower, xUpper, yLower, yUpper, common⟩ :=
    truncatedTriangle_diagonal_point a b c u time uBounds.1.le uBounds.2 lower upper
  change Affine.line q (a - q) x = Affine.line c (m - c) y at common
  have flip := continuationReading_diagonal_flip_of_subdivision steps subdivide q c a m x y
    xLower xUpper yLower yUpper common
  have cyclic := (continuationReading_rotate_one steps ⟨m, c, a⟩).trans
    (continuationReading_rotate_one steps ⟨a, m, c⟩)
  rw [cyclic] at flip
  have original := continuationReading_first_negative steps axis cut b c a bNegative cPositive.le
    aPositive.le (Or.inl cPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨q, c, a⟩ + continuationReading steps ⟨q, a,
      Affine.line b (a - b) (AffineCut.fraction (AffineCut.reading false first last b)
        (AffineCut.reading false first last a))⟩ at original
  rw [pEqual] at original
  have middleNonnegative : 0 ≤ AffineCut.level first last m := by rw [middleZero]
  have child := continuationReading_first_negative steps axis cut b c m bNegative cPositive.le
    middleNonnegative (Or.inl cPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, m⟩ =
    continuationReading steps ⟨q, c, m⟩ + continuationReading steps ⟨q, m,
      Affine.line b (m - b) (AffineCut.fraction (AffineCut.reading false first last b)
        (AffineCut.reading false first last m))⟩ at child
  rw [endpoint] at child
  have zero : continuationReading steps ⟨q, m, m⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [zero] at child
  have firstChild : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ =
      continuationReading steps ⟨a, m, c⟩ := by
    change CoordinateFan.areaSum (continueCuts ((axis, cut, true) :: steps) [⟨a, m, c⟩]) = _
    rw [continueCuts_inside steps axis cut true [⟨a, m, c⟩] (by
      intro item member
      cases member with
      | head => exact ⟨aPositive.le, middleNonnegative, cPositive.le⟩
      | tail _ impossible => nomatch impossible)]
    rfl
  have originalRotation := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩
  have childRotation := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [← originalRotation, ← childRotation, original, firstChild, child, flip]
    ring1
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper positive

/-- A boundary-to-negative edge split preserves both actual selected cut fans.

The first vertex lies on the cut, the second and split point are strictly
negative, and the third is strictly positive. The child crossing is bounded
between the original crossings, including the original boundary endpoint. -/
theorem continuationReading_boundary_negative_split
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (p b c : Canonical) (time : Rational)
    (pZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) p = 0)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line p (b - p) time) < 0) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨p, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨p, Affine.line p (b - p) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line p (b - p) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line p (b - p) time
  let s := AffineCut.fraction (AffineCut.reading true first last c) (AffineCut.reading true first last p)
  let v := AffineCut.fraction (AffineCut.reading true first last c) (AffineCut.reading true first last b)
  let q := Affine.line c (b - c) v
  let r := Affine.line c (m - c) (AffineCut.fraction (AffineCut.reading true first last c)
    (AffineCut.reading true first last m))
  let k := s * time / (v * (1 - time) + s * time)
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have cReading : 0 < AffineCut.reading true first last c := by rw [readingTrue]; exact cPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have mReading : AffineCut.reading true first last m < 0 := by rw [readingTrue]; exact middleNegative
  have pReading : AffineCut.reading true first last p = 0 := by rw [readingTrue, pZero]
  have pOpposite : AffineCut.reading true first last p ≤ 0 := by rw [pReading]
  have endpoint := crossingPoint_at_endpoint first last c p true cReading pReading
  change Affine.line c (p - c) s = p at endpoint
  have bound := oppositeEdgeCrossing_between_originals first last c p b true time cReading pOpposite
    bReading.le lower upper
  change 0 ≤ k ∧ k ≤ 1 ∧ r = Affine.line (Affine.line c (p - c) s)
    (q - Affine.line c (p - c) s) k at bound
  rw [endpoint] at bound
  have suffix := subdivide p q c k bound.1 bound.2.1
  rw [← bound.2.2] at suffix
  have rotateWhole := continuationReading_rotate_one steps ⟨p, q, c⟩
  have rotateFirst := continuationReading_rotate_one steps ⟨p, r, c⟩
  have rotateLast := (continuationReading_rotate_one steps ⟨q, c, r⟩).trans
    (continuationReading_rotate_one steps ⟨r, q, c⟩)
  rw [← rotateWhole, ← rotateFirst, ← rotateLast] at suffix
  have pNonnegative : 0 ≤ AffineCut.level first last p := by rw [pZero]
  have original := continuationReading_first_negative steps axis cut b c p bNegative cPositive.le
    pNonnegative (Or.inl cPositive)
  have reverseQ := crossingPoint_reverse first last c b true cReading bReading
  rw [Bool.not_true] at reverseQ
  have bFalse : 0 < AffineCut.reading false first last b := by
    have h := AffineCut.reading_opposite true first last b
    change AffineCut.reading false first last b = -AffineCut.reading true first last b at h
    rw [h]
    have sign := Arithmetic.neg_lt_neg_direct bReading
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have pFalse : AffineCut.reading false first last p = 0 := by
    have h := AffineCut.reading_opposite true first last p
    change AffineCut.reading false first last p = -AffineCut.reading true first last p at h
    rw [h, pReading]
    ring1
  have bEndpoint := crossingPoint_at_endpoint first last b p false bFalse pFalse
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, p⟩ =
    continuationReading steps ⟨Affine.line b (c - b) (AffineCut.fraction
      (AffineCut.reading false first last b) (AffineCut.reading false first last c)), c, p⟩ +
    continuationReading steps ⟨Affine.line b (c - b) (AffineCut.fraction
      (AffineCut.reading false first last b) (AffineCut.reading false first last c)), p,
      Affine.line b (p - b) (AffineCut.fraction (AffineCut.reading false first last b)
        (AffineCut.reading false first last p))⟩ at original
  rw [← reverseQ, bEndpoint] at original
  have zeroQ : continuationReading steps ⟨q, p, p⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, p⟩ =
    continuationReading steps ⟨q, c, p⟩ + continuationReading steps ⟨q, p, p⟩ at original
  rw [zeroQ] at original
  have firstChild := continuationReading_first_negative steps axis cut m c p middleNegative cPositive.le
    pNonnegative (Or.inl cPositive)
  have reverseR := crossingPoint_reverse first last c m true cReading mReading
  rw [Bool.not_true] at reverseR
  have mFalse : 0 < AffineCut.reading false first last m := by
    have h := AffineCut.reading_opposite true first last m
    change AffineCut.reading false first last m = -AffineCut.reading true first last m at h
    rw [h]
    have sign := Arithmetic.neg_lt_neg_direct mReading
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have mEndpoint := crossingPoint_at_endpoint first last m p false mFalse pFalse
  change continuationReading ((axis, cut, true) :: steps) ⟨m, c, p⟩ =
    continuationReading steps ⟨Affine.line m (c - m) (AffineCut.fraction
      (AffineCut.reading false first last m) (AffineCut.reading false first last c)), c, p⟩ +
    continuationReading steps ⟨Affine.line m (c - m) (AffineCut.fraction
      (AffineCut.reading false first last m) (AffineCut.reading false first last c)), p,
      Affine.line m (p - m) (AffineCut.fraction (AffineCut.reading false first last m)
        (AffineCut.reading false first last p))⟩ at firstChild
  rw [← reverseR, mEndpoint] at firstChild
  have zeroR : continuationReading steps ⟨r, p, p⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change continuationReading ((axis, cut, true) :: steps) ⟨m, c, p⟩ =
    continuationReading steps ⟨r, c, p⟩ + continuationReading steps ⟨r, p, p⟩ at firstChild
  rw [zeroR] at firstChild
  have secondChild := continuationReading_first_positive steps axis cut c m b cPositive middleNegative bNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨c, m, b⟩ =
    continuationReading steps ⟨c, r, q⟩ at secondChild
  have originalTurn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨p, b, c⟩
  have firstTurn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨p, m, c⟩
  have secondTurn := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨b, c, m⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩)
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨p, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨p, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [← originalTurn, ← firstTurn, ← secondTurn, original, firstChild, secondChild]
    simpa only [_root_.add_zero] using suffix
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut p b c time lower upper positive

/-- A mixed crossing split after the cut preserves both actual selected fans.

The positive first and third vertices and negative second vertex define the
original crossing. The original and first child are each split at their own
cached crossing, and the remaining boundary-to-negative segment is subdivided
through the same suffix. -/
theorem continuationReading_mixed_positive_after_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) < 0) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading true first last a) (AffineCut.reading true first last b)
  let p := Affine.line a (b - a) s
  let t := AffineCut.fraction (AffineCut.reading true first last a) (AffineCut.reading true first last m)
  let w := (time - s) / (1 - s)
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have mReading : AffineCut.reading true first last m < 0 := by rw [readingTrue]; exact middleNegative
  have sBounds := AffineCut.fraction_bounds aReading bReading.le
  have tBounds := AffineCut.fraction_bounds aReading mReading.le
  have pReading : AffineCut.reading true first last p = 0 := by
    change AffineCut.reading true first last (Affine.line a (b - a) s) = 0
    rw [AffineCut.reading_affine]
    exact AffineCut.fraction_zero aReading bReading.le
  have pZero : AffineCut.level first last p = 0 := by rw [← readingTrue]; exact pReading
  have childZero : AffineCut.level first last (Affine.line a (m - a) t) = 0 := by
    rw [← readingTrue, AffineCut.reading_affine]
    exact AffineCut.fraction_zero aReading mReading.le
  have same := crossing_after_subdivision first last a b true time aReading bReading mReading
  change Affine.line a (m - a) t = p at same
  have wBounds := split_after_crossing_parameter first last a b true time aReading bReading mReading upper
  change 0 ≤ w ∧ w ≤ 1 ∧ m = Affine.line p (b - p) w at wBounds
  have original := continuationReading_mixed_positive_on_side steps subdivide axis cut side a b c s
    aPositive bNegative cPositive pZero sBounds.1.le sBounds.2
  have child := continuationReading_mixed_positive_on_side steps subdivide axis cut side a m c t
    aPositive middleNegative cPositive childZero tBounds.1.le tBounds.2
  rw [same] at child
  have mNegative : AffineCut.level first last (Affine.line p (b - p) w) < 0 := by
    rw [← wBounds.2.2]
    exact middleNegative
  have tail := continuationReading_boundary_negative_split steps subdivide axis cut side p b c w
    pZero bNegative cPositive mNegative wBounds.1 wBounds.2.1
  rw [← wBounds.2.2] at tail
  change continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, side) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, side) :: steps) ⟨m, b, c⟩
  rw [original, tail, child]
  ring1

/-- Every bounded mixed-sign split preserves either actual selected half.

The first and third vertices lie strictly on the positive side and the second
lies strictly on the negative side. Each original and child cut retains its own
crossing data, followed by the same suffix satisfying the subdivision law. -/
theorem continuationReading_subdivide_mixed_positive_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let value := AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
    (Affine.line a (b - a) time)
  by_cases middlePositive : 0 < value
  · exact continuationReading_mixed_positive_before_side steps subdivide axis cut side a b c time
      aPositive bNegative cPositive middlePositive lower upper
  · by_cases middleNegative : value < 0
    · exact continuationReading_mixed_positive_after_side steps subdivide axis cut side a b c time
        aPositive bNegative cPositive middleNegative upper
    · have middleZero : value = 0 := Basic.le_antisymm _ _
        (Arithmetic.le_of_not_gt_direct middlePositive) (Arithmetic.le_of_not_gt_direct middleNegative)
      exact continuationReading_mixed_positive_on_side steps subdivide axis cut side a b c time
        aPositive bNegative cPositive middleZero lower upper

/-- A negative-side mixed crossing split retains the original selected fan.

The first and third vertices and the split point are strictly negative, while
the second vertex is positive. The first child is excluded and the original
and second-child crossings are independently computed on the same segment. -/
theorem continuationReading_mixed_negative_before_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (middleNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) < 0) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let p := Affine.line b (a - b) (AffineCut.fraction (AffineCut.reading true first last b)
    (AffineCut.reading true first last a))
  let q := Affine.line b (c - b) (AffineCut.fraction (AffineCut.reading true first last b)
    (AffineCut.reading true first last c))
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have bReading : 0 < AffineCut.reading true first last b := by rw [readingTrue]; exact bPositive
  have aReading : AffineCut.reading true first last a < 0 := by rw [readingTrue]; exact aNegative
  have mReading : AffineCut.reading true first last m < 0 := by rw [readingTrue]; exact middleNegative
  have reverseMiddle : Affine.line b (a - b) (1 - time) = m := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - time) = time := by ring1
    rw [double]
  have middleReverse : AffineCut.reading true first last
      (Affine.line b (a - b) (1 - time)) < 0 := by rw [reverseMiddle]; exact mReading
  have same := crossing_after_subdivision first last b a true (1 - time) bReading aReading middleReverse
  rw [reverseMiddle] at same
  change Affine.line b (m - b) (AffineCut.fraction (AffineCut.reading true first last b)
    (AffineCut.reading true first last m)) = p at same
  have original := continuationReading_first_positive steps axis cut b c a bPositive cNegative aNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨b, q, p⟩ at original
  have child := continuationReading_first_positive steps axis cut b c m bPositive cNegative middleNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, m⟩ =
    continuationReading steps ⟨b, q, Affine.line b (m - b)
      (AffineCut.fraction (AffineCut.reading true first last b) (AffineCut.reading true first last m))⟩ at child
  rw [same] at child
  have negativeBound (point : Canonical) (h : AffineCut.level first last point < 0) :
      0 ≤ AffineCut.reading false first last point := by
    have reverse := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at reverse
    rw [reverse, readingTrue]
    have sign := Arithmetic.neg_le_neg_direct h.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have firstZero : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head => exact ⟨negativeBound a aNegative, negativeBound m middleNegative, negativeBound c cNegative⟩
    | tail _ impossible => nomatch impossible
  have originalTurn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩
  have childTurn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [← originalTurn, ← childTurn, original, child, firstZero]
    ring1
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper positive

/-- A negative-to-positive mixed split on the cut retains its boundary occurrence.

The original positive-apex cache and the second child's negative-apex cache
retain the same crossing points. The first child lies in the opposite closed
half, and the second child's repeated boundary occurrence has zero reading. -/
theorem continuationReading_mixed_negative_on_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (middleZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time) = 0) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let q := Affine.line b (c - b) (AffineCut.fraction (AffineCut.reading true first last b)
    (AffineCut.reading true first last c))
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have bReading : 0 < AffineCut.reading true first last b := by rw [readingTrue]; exact bPositive
  have aReading : AffineCut.reading true first last a < 0 := by rw [readingTrue]; exact aNegative
  have cReading : AffineCut.reading true first last c < 0 := by rw [readingTrue]; exact cNegative
  have cFalse : 0 < AffineCut.reading false first last c := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct cNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have mReading : AffineCut.reading true first last m = 0 := by rw [readingTrue, middleZero]
  have mFalse : AffineCut.reading false first last m = 0 := by rw [readingFalse, middleZero]; ring1
  have reverseMiddle : Affine.line b (a - b) (1 - time) = m := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - time) = time := by ring1
    rw [double]
  have reverseZero : AffineCut.reading true first last (Affine.line b (a - b) (1 - time)) = 0 := by
    rw [reverseMiddle]; exact mReading
  have parameter := crossing_parameter_of_zero first last b a true (1 - time) bReading aReading.le reverseZero
  have pEqual : Affine.line b (a - b) (AffineCut.fraction (AffineCut.reading true first last b)
      (AffineCut.reading true first last a)) = m := by rw [← parameter, reverseMiddle]
  have reverseQ := crossingPoint_reverse first last b c true bReading cReading
  rw [Bool.not_true] at reverseQ
  have endpoint := crossingPoint_at_endpoint first last c m false cFalse mFalse
  have original := continuationReading_first_positive steps axis cut b c a bPositive cNegative aNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨b, q, Affine.line b (a - b)
      (AffineCut.fraction (AffineCut.reading true first last b) (AffineCut.reading true first last a))⟩ at original
  rw [pEqual] at original
  have middleNonnegative : 0 ≤ AffineCut.level first last m := by rw [middleZero]
  have child := continuationReading_first_negative steps axis cut c m b cNegative middleNonnegative
    bPositive.le (Or.inr bPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, m, b⟩ =
    continuationReading steps ⟨Affine.line c (m - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last m)), m, b⟩ +
    continuationReading steps ⟨Affine.line c (m - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last m)), b,
      Affine.line c (b - c) (AffineCut.fraction (AffineCut.reading false first last c)
        (AffineCut.reading false first last b))⟩ at child
  rw [endpoint, ← reverseQ] at child
  have repeated : continuationReading steps ⟨m, m, b⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [repeated] at child
  have negativeBound (point : Canonical) (h : AffineCut.level first last point ≤ 0) :
      0 ≤ AffineCut.reading false first last point := by
    rw [readingFalse]
    have sign := Arithmetic.neg_le_neg_direct h
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have firstZero : continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head => exact ⟨negativeBound a aNegative.le, negativeBound m (by rw [middleZero]),
        negativeBound c cNegative.le⟩
    | tail _ impossible => nomatch impossible
  have originalTurn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩
  have childTurn := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨b, c, m⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩)
  have fanTurn := continuationReading_rotate_one steps ⟨m, b, q⟩
  rw [← fanTurn] at child
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [← originalTurn, ← childTurn, original, child, firstZero]
    ring1
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper positive

/-- A negative-to-positive mixed split beyond the cut compares the actual fans.

The original and both children retain their own crossing data. The cut of the
first child lies between the two original crossings, and two bounded suffix
subdivisions compare the resulting ordered fan occurrences. -/
theorem continuationReading_mixed_negative_after_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (middlePositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (Affine.line a (b - a) time)) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let rev := 1 - time
  let s := AffineCut.fraction (AffineCut.reading true first last b) (AffineCut.reading true first last a)
  let p := Affine.line b (a - b) s
  let q := Affine.line b (c - b) (AffineCut.fraction (AffineCut.reading true first last b)
    (AffineCut.reading true first last c))
  let u := AffineCut.fraction (AffineCut.reading true first last m) (AffineCut.reading true first last c)
  let r := Affine.line m (c - m) u
  let k := rev / s
  let j := (rev * (1 - u)) / s
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have bReading : 0 < AffineCut.reading true first last b := by rw [readingTrue]; exact bPositive
  have aReading : AffineCut.reading true first last a < 0 := by rw [readingTrue]; exact aNegative
  have cReading : AffineCut.reading true first last c < 0 := by rw [readingTrue]; exact cNegative
  have mReading : 0 < AffineCut.reading true first last m := by rw [readingTrue]; exact middlePositive
  have reverseMiddle : Affine.line b (a - b) rev = m := by
    change Affine.line b (a - b) (1 - time) = m
    rw [Affine.line_reverse]
    have double : 1 - (1 - time) = time := by ring1
    rw [double]
  have revLower : 0 ≤ rev := Arithmetic.sub_nonneg_direct upper
  have revReading : 0 < AffineCut.reading true first last (Affine.line b (a - b) rev) := by
    rw [reverseMiddle]; exact mReading
  have firstBound := split_before_crossing_parameter first last b a true rev bReading aReading.le revReading revLower
  rw [reverseMiddle] at firstBound
  change 0 ≤ k ∧ k ≤ 1 ∧ m = Affine.line b (p - b) k at firstBound
  have sPositive := (AffineCut.fraction_bounds bReading aReading.le).1
  have before : rev ≤ s := by
    have product := Arithmetic.mul_le_mul_of_nonneg_right_direct firstBound.2.1 sPositive.le
    have cancel : k * s = rev := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ sPositive.ne'
    rw [cancel] at product
    exact product.trans_eq (by ring1)
  have crossingBound := childCrossing_between_originals first last b a c true rev bReading aReading.le
    cReading.le revLower before revReading
  rw [reverseMiddle] at crossingBound
  change 0 ≤ j ∧ j ≤ 1 ∧ r = Affine.line q (p - q) j at crossingBound
  have reverseKLower : 0 ≤ 1 - k := Arithmetic.sub_nonneg_direct firstBound.2.1
  have reverseKUpper : 1 - k ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct firstBound.1 1).trans_eq (by ring1)
  have reversePoint : m = Affine.line p (b - p) (1 - k) := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - k) = k := by ring1
    rw [double]
    exact firstBound.2.2
  have splitFirst := subdivide q p b j crossingBound.1 crossingBound.2.1
  rw [← crossingBound.2.2] at splitFirst
  have turnOriginal := continuationReading_rotate_one steps ⟨b, q, p⟩
  have turnFirst := continuationReading_rotate_one steps ⟨q, r, b⟩
  have turnSecond := continuationReading_rotate_one steps ⟨b, r, p⟩
  rw [turnOriginal, ← turnFirst, turnSecond] at splitFirst
  have splitSecond := subdivide p b r (1 - k) reverseKLower reverseKUpper
  rw [← reversePoint] at splitSecond
  have turnWhole := continuationReading_rotate_one steps ⟨p, b, r⟩
  have turnChild := continuationReading_rotate_one steps ⟨p, m, r⟩
  have turnOther := (continuationReading_rotate_one steps ⟨b, r, m⟩).trans
    (continuationReading_rotate_one steps ⟨m, b, r⟩)
  rw [← turnWhole, ← turnChild, ← turnOther] at splitSecond
  have original := continuationReading_first_positive steps axis cut b c a bPositive cNegative aNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨b, q, p⟩ at original
  have same := crossingPoint_subsegment first last b a true rev bReading aReading.le revReading
  rw [reverseMiddle] at same
  change Affine.line m (a - m) (AffineCut.fraction (AffineCut.reading true first last m)
    (AffineCut.reading true first last a)) = p at same
  have firstChild := continuationReading_first_positive steps axis cut m c a middlePositive cNegative aNegative
  change continuationReading ((axis, cut, true) :: steps) ⟨m, c, a⟩ =
    continuationReading steps ⟨m, r, Affine.line m (a - m)
      (AffineCut.fraction (AffineCut.reading true first last m) (AffineCut.reading true first last a))⟩ at firstChild
  rw [same] at firstChild
  have secondChild := continuationReading_first_negative steps axis cut c m b cNegative middlePositive.le
    bPositive.le (Or.inl middlePositive)
  have reverseR := crossingPoint_reverse first last m c true mReading cReading
  have reverseQ := crossingPoint_reverse first last b c true bReading cReading
  rw [Bool.not_true] at reverseR reverseQ
  change continuationReading ((axis, cut, true) :: steps) ⟨c, m, b⟩ =
    continuationReading steps ⟨Affine.line c (m - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last m)), m, b⟩ +
    continuationReading steps ⟨Affine.line c (m - c) (AffineCut.fraction
      (AffineCut.reading false first last c) (AffineCut.reading false first last m)), b,
      Affine.line c (b - c) (AffineCut.fraction (AffineCut.reading false first last c)
        (AffineCut.reading false first last b))⟩ at secondChild
  rw [← reverseR, ← reverseQ] at secondChild
  change continuationReading ((axis, cut, true) :: steps) ⟨c, m, b⟩ =
    continuationReading steps ⟨r, m, b⟩ + continuationReading steps ⟨r, b, q⟩ at secondChild
  have originalTurn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩
  have firstTurn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, m, c⟩
  have secondTurn := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨b, c, m⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩)
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [← originalTurn, ← firstTurn, ← secondTurn, original, firstChild, secondChild, splitFirst, splitSecond]
    ring1
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper positive

/-- Every bounded opposite mixed-sign split preserves either selected half.

The first and third vertices are strictly negative and the second is strictly
positive. Each original and child cut retains its actual crossing data before
the unchanged suffix, which satisfies the subdivision law. -/
theorem continuationReading_subdivide_mixed_negative_side
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let value := AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
    (Affine.line a (b - a) time)
  by_cases middleNegative : value < 0
  · exact continuationReading_mixed_negative_before_side steps subdivide axis cut side a b c time
      aNegative bPositive cNegative middleNegative lower upper
  · by_cases middlePositive : 0 < value
    · exact continuationReading_mixed_negative_after_side steps subdivide axis cut side a b c time
        aNegative bPositive cNegative middlePositive lower upper
    · have middleZero : value = 0 := Basic.le_antisymm _ _
        (Arithmetic.le_of_not_gt_direct middlePositive) (Arithmetic.le_of_not_gt_direct middleNegative)
      exact continuationReading_mixed_negative_on_side steps subdivide axis cut side a b c time
        aNegative bPositive cNegative middleZero lower upper

/-- A containing original cut transports the suffix subdivision law to its actual children. -/
private theorem continuationReading_subdivide_one_cut_contained
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (inside : AffineCut.InHalf side (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨a, b, c⟩) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let m := Affine.line a (b - a) time
  have middle := segment_in_half side _ _ a b time inside.1 inside.2.1 lower upper
  have contained (triangle : CoordinateTriangle)
      (h : AffineCut.InHalf side (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
      continuationReading ((axis, cut, side) :: steps) triangle = continuationReading steps triangle := by
    apply continueCuts_inside
    intro item member
    cases member with
    | head => exact h
    | tail _ impossible => nomatch impossible
  change continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
    continuationReading ((axis, cut, side) :: steps) ⟨a, m, c⟩ +
      continuationReading ((axis, cut, side) :: steps) ⟨m, b, c⟩
  have firstInside : AffineCut.InHalf side (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨a, m, c⟩ := ⟨inside.1, middle, inside.2.2⟩
  have secondInside : AffineCut.InHalf side (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨m, b, c⟩ := ⟨middle, inside.2.1, inside.2.2⟩
  rw [contained ⟨a, b, c⟩ inside, contained ⟨a, m, c⟩ firstInside,
    contained ⟨m, b, c⟩ secondInside]
  exact subdivide a b c time lower upper

/-- Every strict vertex sign pattern preserves subdivision through the actual cut and suffix.

The axis and selected side are arbitrary. All three vertices have nonzero cut
levels; the triangle itself may be degenerate and the split may be an endpoint
or lie on the cut. The unchanged suffix must satisfy subdivision for all inputs. -/
theorem continuationReading_subdivide_strict_vertices
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNonzero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a ≠ 0)
    (bNonzero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b ≠ 0)
    (cNonzero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c ≠ 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  have negative_of_not_positive {v : Rational} (h : ¬ 0 < v) (nonzero : v ≠ 0) : v < 0 := by
    have nonpositive : v ≤ 0 := Arithmetic.le_of_not_gt_direct h
    exact ⟨nonpositive, fun reverse => nonzero (Basic.le_antisymm v 0 nonpositive reverse)⟩
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have positiveBound (point : Canonical) (h : 0 < AffineCut.level first last point) :
      0 ≤ AffineCut.reading true first last point := by rw [readingTrue]; exact h.le
  have negativeBound (point : Canonical) (h : AffineCut.level first last point < 0) :
      0 ≤ AffineCut.reading false first last point := by
    have reverse := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at reverse
    rw [reverse, readingTrue]
    have sign := Arithmetic.neg_le_neg_direct h.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  by_cases aPositive : 0 < AffineCut.level first last a
  · by_cases bPositive : 0 < AffineCut.level first last b
    · by_cases cPositive : 0 < AffineCut.level first last c
      · have inside : AffineCut.InHalf true first last ⟨a, b, c⟩ :=
          ⟨positiveBound a aPositive, positiveBound b bPositive, positiveBound c cPositive⟩
        cases side with
        | true =>
            exact continuationReading_subdivide_one_cut_contained steps subdivide axis cut true a b c time
              lower upper inside
        | false => exact continuationReading_subdivide_opposite steps axis cut false a b c time lower upper inside
      · have cNegative := negative_of_not_positive cPositive cNonzero
        exact continuationReading_subdivide_opposite_negative_side steps subdivide axis cut side c a b time
          cNegative aPositive bPositive lower upper
    · have bNegative := negative_of_not_positive bPositive bNonzero
      by_cases cPositive : 0 < AffineCut.level first last c
      · exact continuationReading_subdivide_mixed_positive_side steps subdivide axis cut side a b c time
          aPositive bNegative cPositive lower upper
      · have cNegative := negative_of_not_positive cPositive cNonzero
        exact continuationReading_subdivide_first_positive_side steps subdivide axis cut side a b c time
          aPositive bNegative cNegative lower upper
  · have aNegative := negative_of_not_positive aPositive aNonzero
    by_cases bPositive : 0 < AffineCut.level first last b
    · by_cases cPositive : 0 < AffineCut.level first last c
      · exact continuationReading_subdivide_first_negative_side steps subdivide axis cut side a b c time
          aNegative bPositive.le cPositive.le lower upper
      · have cNegative := negative_of_not_positive cPositive cNonzero
        exact continuationReading_subdivide_mixed_negative_side steps subdivide axis cut side a b c time
          aNegative bPositive cNegative lower upper
    · have bNegative := negative_of_not_positive bPositive bNonzero
      by_cases cPositive : 0 < AffineCut.level first last c
      · exact continuationReading_subdivide_opposite_positive_side steps subdivide axis cut side c a b time
          cPositive aNegative bNegative lower upper
      · have cNegative := negative_of_not_positive cPositive cNonzero
        have inside : AffineCut.InHalf false first last ⟨a, b, c⟩ :=
          ⟨negativeBound a aNegative, negativeBound b bNegative, negativeBound c cNegative⟩
        cases side with
        | true => exact continuationReading_subdivide_opposite steps axis cut true a b c time lower upper inside
        | false =>
            exact continuationReading_subdivide_one_cut_contained steps subdivide axis cut false a b c time
              lower upper inside

/-- A boundary first vertex permits subdivision toward the positive second vertex.

The third vertex is negative. Each cut retains its boundary occurrence and
its own crossing cache; the child crossing lies on the original cut segment.
The same suffix subdivision law compares the resulting ordered fans. -/
theorem continuationReading_subdivide_first_boundary_positive
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a = 0)
    (bPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  by_cases atStart : time = 0
  · rw [atStart]
    exact continuationReading_subdivide_zero ((axis, cut, side) :: steps) a b c
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading false first last c) (AffineCut.reading false first last a)
  let v := AffineCut.fraction (AffineCut.reading false first last c) (AffineCut.reading false first last b)
  let q := Affine.line c (b - c) v
  let r := Affine.line c (m - c) (AffineCut.fraction (AffineCut.reading false first last c)
    (AffineCut.reading false first last m))
  let k := s * time / (v * (1 - time) + s * time)
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : AffineCut.reading true first last a = 0 := by rw [readingTrue, aZero]
  have aFalse : AffineCut.reading false first last a = 0 := by rw [readingFalse, aZero]; ring1
  have cFalse : 0 < AffineCut.reading false first last c := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct cNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have bFalse : AffineCut.reading false first last b ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct bPositive.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have timePositive : 0 < time :=
    ⟨lower, fun reverse => atStart (Basic.le_antisymm time 0 reverse lower)⟩
  have mPositive : 0 < AffineCut.level first last m := by
    rw [← readingTrue]
    change 0 < AffineCut.reading true first last (Affine.line a (b - a) time)
    rw [AffineCut.reading_affine, aReading, readingTrue]
    have equal : (0 : Rational) + time * (AffineCut.level first last b - 0) =
        time * AffineCut.level first last b := by ring1
    rw [equal]
    exact Arithmetic.mul_pos_direct timePositive bPositive
  have endpoint := crossingPoint_at_endpoint first last c a false cFalse aFalse
  change Affine.line c (a - c) s = a at endpoint
  have bound := oppositeEdgeCrossing_between_originals first last c a b false time cFalse
    (show AffineCut.reading false first last a ≤ 0 by rw [aFalse]) bFalse lower upper
  change 0 ≤ k ∧ k ≤ 1 ∧ r = Affine.line (Affine.line c (a - c) s)
    (q - Affine.line c (a - c) s) k at bound
  rw [endpoint] at bound
  have reverseLower : 0 ≤ 1 - k := Arithmetic.sub_nonneg_direct bound.2.1
  have reverseUpper : 1 - k ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct bound.1 1).trans_eq (by ring1)
  have reversePoint : r = Affine.line q (a - q) (1 - k) := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - k) = k := by ring1
    rw [double]
    exact bound.2.2
  have firstSplit := subdivide q a b (1 - k) reverseLower reverseUpper
  rw [← reversePoint] at firstSplit
  have wholeTurn := continuationReading_rotate_one steps ⟨q, a, b⟩
  have firstTurn := continuationReading_rotate_one steps ⟨q, r, b⟩
  rw [← wholeTurn, ← firstTurn] at firstSplit
  have secondSplit := subdivide a b r time lower upper
  have secondWhole := (continuationReading_rotate_one steps ⟨b, r, a⟩).trans
    (continuationReading_rotate_one steps ⟨a, b, r⟩)
  have secondLast := (continuationReading_rotate_one steps ⟨b, r, m⟩).trans
    (continuationReading_rotate_one steps ⟨m, b, r⟩)
  rw [← secondWhole, ← secondLast] at secondSplit
  have aNonnegative : 0 ≤ AffineCut.level first last a := by rw [aZero]
  have original := continuationReading_first_negative steps axis cut c a b cNegative aNonnegative
    bPositive.le (Or.inr bPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, b⟩ =
    continuationReading steps ⟨Affine.line c (a - c) s, a, b⟩ +
      continuationReading steps ⟨Affine.line c (a - c) s, b, q⟩ at original
  rw [endpoint] at original
  have firstChild := continuationReading_first_negative steps axis cut c a m cNegative aNonnegative
    mPositive.le (Or.inr mPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, m⟩ =
    continuationReading steps ⟨Affine.line c (a - c) s, a, m⟩ +
      continuationReading steps ⟨Affine.line c (a - c) s, m, r⟩ at firstChild
  rw [endpoint] at firstChild
  have secondChild := continuationReading_first_negative steps axis cut c m b cNegative mPositive.le
    bPositive.le (Or.inl mPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, m, b⟩ =
    continuationReading steps ⟨r, m, b⟩ + continuationReading steps ⟨r, b, q⟩ at secondChild
  have zero (x : Canonical) : continuationReading steps ⟨a, a, x⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [zero] at original firstChild
  have turnOriginal := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨b, c, a⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩)
  have turnFirst := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, c, a⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, m, c⟩)
  have turnSecond := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨b, c, m⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩)
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [← turnOriginal, ← turnFirst, ← turnSecond, original, firstChild, secondChild]
    rw [firstSplit, secondSplit]
    ring1
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper positive

/-- A boundary first vertex permits subdivision toward the negative second vertex.

The third vertex is positive. The split point remains negative except at the
initial endpoint, which is handled separately, and the actual child crossings
are compared through the unchanged suffix. -/
theorem continuationReading_subdivide_first_boundary_negative
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a = 0)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  by_cases atStart : time = 0
  · rw [atStart]
    exact continuationReading_subdivide_zero ((axis, cut, side) :: steps) a b c
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have timePositive : 0 < time :=
    ⟨lower, fun reverse => atStart (Basic.le_antisymm time 0 reverse lower)⟩
  have middleNegative : AffineCut.level first last (Affine.line a (b - a) time) < 0 := by
    rw [← readingTrue, AffineCut.reading_affine, readingTrue, readingTrue, aZero]
    have equal : (0 : Rational) + time * (AffineCut.level first last b - 0) =
        time * AffineCut.level first last b := by ring1
    rw [equal]
    exact Arithmetic.mul_neg_of_pos_of_neg_direct timePositive bNegative
  exact continuationReading_boundary_negative_split steps subdivide axis cut side a b c time
    aZero bNegative cPositive middleNegative lower upper

/-- A one-sided original triangle preserves subdivision for either selected half. -/
private theorem continuationReading_subdivide_one_sided
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (half side : Bool) (a b c : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (inside : AffineCut.InHalf half (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨a, b, c⟩) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  cases half with
  | false =>
      cases side with
      | false =>
          exact continuationReading_subdivide_one_cut_contained steps subdivide axis cut false a b c time
            lower upper inside
      | true => exact continuationReading_subdivide_opposite steps axis cut true a b c time lower upper inside
  | true =>
      cases side with
      | false => exact continuationReading_subdivide_opposite steps axis cut false a b c time lower upper inside
      | true =>
          exact continuationReading_subdivide_one_cut_contained steps subdivide axis cut true a b c time
            lower upper inside

/-- Subdivision is preserved when the first original vertex is on the cut.

The other vertices and the split parameter are arbitrary, including repeated
boundary points. The actual original and child cuts use the same suffix, whose
all-input subdivision law is assumed. -/
theorem continuationReading_subdivide_first_boundary
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a = 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have positiveBound (point : Canonical) (h : 0 ≤ AffineCut.level first last point) :
      0 ≤ AffineCut.reading true first last point := by rw [readingTrue]; exact h
  have negativeBound (point : Canonical) (h : AffineCut.level first last point ≤ 0) :
      0 ≤ AffineCut.reading false first last point := by
    have reverse := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at reverse
    rw [reverse, readingTrue]
    have sign := Arithmetic.neg_le_neg_direct h
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have aPositive : 0 ≤ AffineCut.level first last a := by rw [aZero]
  have aNegative : AffineCut.level first last a ≤ 0 := by rw [aZero]
  by_cases bPositive : 0 < AffineCut.level first last b
  · by_cases cNegative : AffineCut.level first last c < 0
    · exact continuationReading_subdivide_first_boundary_positive steps subdivide axis cut side a b c time
        aZero bPositive cNegative lower upper
    · have cPositive : 0 ≤ AffineCut.level first last c := Arithmetic.le_of_not_gt_direct cNegative
      exact continuationReading_subdivide_one_sided steps subdivide axis cut true side a b c time lower upper
        ⟨positiveBound a aPositive, positiveBound b bPositive.le, positiveBound c cPositive⟩
  · have bNegative : AffineCut.level first last b ≤ 0 := Arithmetic.le_of_not_gt_direct bPositive
    by_cases cPositive : 0 < AffineCut.level first last c
    · by_cases bStrict : AffineCut.level first last b < 0
      · exact continuationReading_subdivide_first_boundary_negative steps subdivide axis cut side a b c time
          aZero bStrict cPositive lower upper
      · have bNonnegative : 0 ≤ AffineCut.level first last b := Arithmetic.le_of_not_gt_direct bStrict
        exact continuationReading_subdivide_one_sided steps subdivide axis cut true side a b c time lower upper
          ⟨positiveBound a aPositive, positiveBound b bNonnegative, positiveBound c cPositive.le⟩
    · have cNegative : AffineCut.level first last c ≤ 0 := Arithmetic.le_of_not_gt_direct cPositive
      exact continuationReading_subdivide_one_sided steps subdivide axis cut false side a b c time lower upper
        ⟨negativeBound a aNegative, negativeBound b bNegative, negativeBound c cNegative⟩

/-- A positive-to-boundary edge split retains the actual opposite crossing fan.

The third vertex is negative. The original and child caches retain their
crossings, including the repeated original boundary vertex. Their ordered
fans are compared using bounded subdivisions through the same suffix. -/
theorem continuationReading_subdivide_second_boundary_positive
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b = 0)
    (cNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  by_cases atEnd : time = 1
  · rw [atEnd]
    exact continuationReading_subdivide_one ((axis, cut, side) :: steps) a b c
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading false first last c) (AffineCut.reading false first last a)
  let v := AffineCut.fraction (AffineCut.reading false first last c) (AffineCut.reading false first last b)
  let p := Affine.line c (a - c) s
  let r := Affine.line c (m - c) (AffineCut.fraction (AffineCut.reading false first last c)
    (AffineCut.reading false first last m))
  let k := s * time / (v * (1 - time) + s * time)
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have bReading : AffineCut.reading true first last b = 0 := by rw [readingTrue, bZero]
  have bFalse : AffineCut.reading false first last b = 0 := by rw [readingFalse, bZero]; ring1
  have cFalse : 0 < AffineCut.reading false first last c := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct cNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have aFalse : AffineCut.reading false first last a ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct aPositive.le
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have timeStrict : time < 1 := ⟨upper, fun reverse => atEnd (Basic.le_antisymm time 1 upper reverse)⟩
  have remainingPositive : 0 < 1 - time := Arithmetic.sub_pos_direct timeStrict
  have mPositive : 0 < AffineCut.level first last m := by
    rw [← readingTrue]
    change 0 < AffineCut.reading true first last (Affine.line a (b - a) time)
    rw [AffineCut.reading_affine, bReading, readingTrue]
    have equal : AffineCut.level first last a + time * (0 - AffineCut.level first last a) =
        (1 - time) * AffineCut.level first last a := by ring1
    rw [equal]
    exact Arithmetic.mul_pos_direct remainingPositive aPositive
  have endpoint := crossingPoint_at_endpoint first last c b false cFalse bFalse
  change Affine.line c (b - c) v = b at endpoint
  have bound := oppositeEdgeCrossing_between_originals first last c a b false time cFalse aFalse
    (show AffineCut.reading false first last b ≤ 0 by rw [bFalse]) lower upper
  change 0 ≤ k ∧ k ≤ 1 ∧ r = Affine.line p (Affine.line c (b - c) v - p) k at bound
  rw [endpoint] at bound
  have reverseLower : 0 ≤ 1 - k := Arithmetic.sub_nonneg_direct bound.2.1
  have reverseUpper : 1 - k ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct bound.1 1).trans_eq (by ring1)
  have reversePoint : r = Affine.line b (p - b) (1 - k) := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - k) = k := by ring1
    rw [double]
    exact bound.2.2
  have firstSplit := subdivide a b p time lower upper
  have turnWhole := continuationReading_rotate_one steps ⟨p, a, b⟩
  have turnFirst := continuationReading_rotate_one steps ⟨p, a, m⟩
  have turnLast := continuationReading_rotate_one steps ⟨p, m, b⟩
  rw [turnWhole, turnFirst, turnLast] at firstSplit
  have secondSplit := subdivide b p m (1 - k) reverseLower reverseUpper
  rw [← reversePoint] at secondSplit
  have secondWhole := continuationReading_rotate_one steps ⟨b, p, m⟩
  have secondFirst := continuationReading_rotate_one steps ⟨b, r, m⟩
  have secondLast := continuationReading_rotate_one steps ⟨r, p, m⟩
  rw [← secondWhole, ← secondFirst, ← secondLast] at secondSplit
  have bNonnegative : 0 ≤ AffineCut.level first last b := by rw [bZero]
  have original := continuationReading_first_negative steps axis cut c a b cNegative aPositive.le
    bNonnegative (Or.inl aPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, b⟩ =
    continuationReading steps ⟨p, a, b⟩ +
      continuationReading steps ⟨p, b, Affine.line c (b - c) v⟩ at original
  rw [endpoint] at original
  have firstChild := continuationReading_first_negative steps axis cut c a m cNegative aPositive.le
    mPositive.le (Or.inl aPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, a, m⟩ =
    continuationReading steps ⟨p, a, m⟩ + continuationReading steps ⟨p, m, r⟩ at firstChild
  have secondChild := continuationReading_first_negative steps axis cut c m b cNegative mPositive.le
    bNonnegative (Or.inl mPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨c, m, b⟩ =
    continuationReading steps ⟨r, m, b⟩ +
      continuationReading steps ⟨r, b, Affine.line c (b - c) v⟩ at secondChild
  rw [endpoint] at secondChild
  have zero (x : Canonical) : continuationReading steps ⟨x, b, b⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [zero] at original secondChild
  have originalTurn := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨b, c, a⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩)
  have firstTurn := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, c, a⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, m, c⟩)
  have secondTurn := (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨b, c, m⟩).trans
    (continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨m, b, c⟩)
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    rw [← originalTurn, ← firstTurn, ← secondTurn, original, firstChild, secondChild, firstSplit, secondSplit]
    ring1
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper positive

/-- Subdivision is preserved when the second original vertex is on the cut.

The other vertices and split parameter are arbitrary, including repeated
boundary points. The original and independently cut children use the same
suffix, whose all-input subdivision law is assumed. -/
theorem continuationReading_subdivide_second_boundary
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (bZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b = 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have positiveBound (point : Canonical) (h : 0 ≤ AffineCut.level first last point) :
      0 ≤ AffineCut.reading true first last point := by rw [readingTrue]; exact h
  have negativeBound (point : Canonical) (h : AffineCut.level first last point ≤ 0) :
      0 ≤ AffineCut.reading false first last point := by
    have reverse := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at reverse
    rw [reverse, readingTrue]
    have sign := Arithmetic.neg_le_neg_direct h
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have bPositive : 0 ≤ AffineCut.level first last b := by rw [bZero]
  have bNegative : AffineCut.level first last b ≤ 0 := by rw [bZero]
  by_cases aPositive : 0 < AffineCut.level first last a
  · by_cases cNegative : AffineCut.level first last c < 0
    · exact continuationReading_subdivide_second_boundary_positive steps subdivide axis cut side a b c time
        aPositive bZero cNegative lower upper
    · have cPositive : 0 ≤ AffineCut.level first last c := Arithmetic.le_of_not_gt_direct cNegative
      exact continuationReading_subdivide_one_sided steps subdivide axis cut true side a b c time lower upper
        ⟨positiveBound a aPositive.le, positiveBound b bPositive, positiveBound c cPositive⟩
  · have aNegative : AffineCut.level first last a ≤ 0 := Arithmetic.le_of_not_gt_direct aPositive
    by_cases cPositive : 0 < AffineCut.level first last c
    · by_cases aStrict : AffineCut.level first last a < 0
      · exact continuationReading_subdivide_first_negative_side steps subdivide axis cut side a b c time
          aStrict bPositive cPositive.le lower upper
      · have aNonnegative : 0 ≤ AffineCut.level first last a := Arithmetic.le_of_not_gt_direct aStrict
        exact continuationReading_subdivide_one_sided steps subdivide axis cut true side a b c time lower upper
          ⟨positiveBound a aNonnegative, positiveBound b bPositive, positiveBound c cPositive.le⟩
    · have cNegative : AffineCut.level first last c ≤ 0 := Arithmetic.le_of_not_gt_direct cPositive
      exact continuationReading_subdivide_one_sided steps subdivide axis cut false side a b c time lower upper
        ⟨negativeBound a aNegative, negativeBound b bNegative, negativeBound c cNegative⟩

/-- A positive-to-negative crossing with a boundary third vertex has one retained fan occurrence.

The original negative-apex cache retains the boundary endpoint and the
independently computed edge crossing. Its repeated boundary occurrence has zero
continued reading, while the nonzero occurrence keeps the original suffix. -/
theorem continuationReading_positive_boundary_crossing
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c = 0) :
    let p := Affine.line a (b - a) (AffineCut.fraction
      (AffineCut.reading true (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
      (AffineCut.reading true (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b))
    continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ = continuationReading steps ⟨c, a, p⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let p := Affine.line a (b - a) (AffineCut.fraction (AffineCut.reading true first last a)
    (AffineCut.reading true first last b))
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have bFalse : 0 < AffineCut.reading false first last b := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct bNegative
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at h
    exact h
  have cFalse : AffineCut.reading false first last c = 0 := by rw [readingFalse, cZero]; ring1
  have endpoint := crossingPoint_at_endpoint first last b c false bFalse cFalse
  have reverse := crossingPoint_reverse first last a b true aReading bReading
  rw [Bool.not_true] at reverse
  have cNonnegative : 0 ≤ AffineCut.level first last c := by rw [cZero]
  have original := continuationReading_first_negative steps axis cut b c a bNegative cNonnegative
    aPositive.le (Or.inr aPositive)
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨Affine.line b (c - b) (AffineCut.fraction
      (AffineCut.reading false first last b) (AffineCut.reading false first last c)), c, a⟩ +
    continuationReading steps ⟨Affine.line b (c - b) (AffineCut.fraction
      (AffineCut.reading false first last b) (AffineCut.reading false first last c)), a,
      Affine.line b (a - b) (AffineCut.fraction (AffineCut.reading false first last b)
        (AffineCut.reading false first last a))⟩ at original
  rw [endpoint, ← reverse] at original
  have zero : continuationReading steps ⟨c, c, a⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change continuationReading ((axis, cut, true) :: steps) ⟨b, c, a⟩ =
    continuationReading steps ⟨c, c, a⟩ + continuationReading steps ⟨c, a, p⟩ at original
  rw [zero] at original
  have turn := continuationReading_rotate_one ((axis, cut, true) :: steps) ⟨a, b, c⟩
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ = continuationReading steps ⟨c, a, p⟩
  rw [← turn, original]
  ring1

/-- A positive-to-negative edge split preserves a boundary third vertex.

The two child cuts retain their own crossings and the original boundary
occurrences. The suffix subdivision law compares the continued fan when the
split is before the cut; on and beyond the cut the remaining child vanishes. -/
theorem continuationReading_subdivide_third_boundary_positive
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aPositive : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (bNegative : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (cZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c = 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading true first last a) (AffineCut.reading true first last b)
  let p := Affine.line a (b - a) s
  let k := time / s
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [readingTrue] at h
    exact h
  have aReading : 0 < AffineCut.reading true first last a := by rw [readingTrue]; exact aPositive
  have bReading : AffineCut.reading true first last b < 0 := by rw [readingTrue]; exact bNegative
  have original := continuationReading_positive_boundary_crossing steps axis cut a b c aPositive bNegative cZero
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨c, a, p⟩ at original
  have negativeBound (point : Canonical) (h : AffineCut.level first last point ≤ 0) :
      0 ≤ AffineCut.reading false first last point := by
    rw [readingFalse]
    have sign := Arithmetic.neg_le_neg_direct h
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have positiveBound (point : Canonical) (h : 0 ≤ AffineCut.level first last point) :
      0 ≤ AffineCut.reading true first last point := by rw [readingTrue]; exact h
  have cNonpositive : AffineCut.level first last c ≤ 0 := by rw [cZero]
  have cNonnegative : 0 ≤ AffineCut.level first last c := by rw [cZero]
  have outside (point : Canonical) (h : AffineCut.level first last point ≤ 0) :
      continuationReading ((axis, cut, true) :: steps) ⟨point, b, c⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head => exact ⟨negativeBound point h, negativeBound b bNegative.le, negativeBound c cNonpositive⟩
    | tail _ impossible => nomatch impossible
  have inside (point : Canonical) (h : 0 ≤ AffineCut.level first last point) :
      continuationReading ((axis, cut, true) :: steps) ⟨a, point, c⟩ =
        continuationReading steps ⟨a, point, c⟩ := by
    apply continueCuts_inside
    intro item member
    cases member with
    | head => exact ⟨positiveBound a aPositive.le, positiveBound point h, positiveBound c cNonnegative⟩
    | tail _ impossible => nomatch impossible
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, true) :: steps) ⟨a, m, c⟩ +
        continuationReading ((axis, cut, true) :: steps) ⟨m, b, c⟩ := by
    by_cases mPositive : 0 < AffineCut.level first last m
    · have mReading : 0 < AffineCut.reading true first last m := by rw [readingTrue]; exact mPositive
      have bound := split_before_crossing_parameter first last a b true time aReading bReading.le mReading lower
      change 0 ≤ k ∧ k ≤ 1 ∧ m = Affine.line a (p - a) k at bound
      have same := crossingPoint_subsegment first last a b true time aReading bReading.le mReading
      change Affine.line m (b - m) (AffineCut.fraction (AffineCut.reading true first last m)
        (AffineCut.reading true first last b)) = p at same
      have child := continuationReading_positive_boundary_crossing steps axis cut m b c mPositive bNegative cZero
      rw [same] at child
      have split := subdivide a p c k bound.1 bound.2.1
      rw [← bound.2.2] at split
      have turn := continuationReading_rotate_one steps ⟨c, a, p⟩
      have turnFirst := continuationReading_rotate_one steps ⟨c, a, m⟩
      have turnLast := continuationReading_rotate_one steps ⟨c, m, p⟩
      rw [turn, turnFirst, turnLast] at split
      have firstTurn := continuationReading_rotate_one steps ⟨c, a, m⟩
      rw [original, inside m mPositive.le, child]
      rw [firstTurn, split]
    · by_cases mNegative : AffineCut.level first last m < 0
      · have mReading : AffineCut.reading true first last m < 0 := by rw [readingTrue]; exact mNegative
        have same := crossing_after_subdivision first last a b true time aReading bReading mReading
        change Affine.line a (m - a) (AffineCut.fraction (AffineCut.reading true first last a)
          (AffineCut.reading true first last m)) = p at same
        have child := continuationReading_positive_boundary_crossing steps axis cut a m c aPositive mNegative cZero
        rw [same] at child
        rw [original, child, outside m mNegative.le]
        ring1
      · have mZero : AffineCut.level first last m = 0 := Basic.le_antisymm _ _
          (Arithmetic.le_of_not_gt_direct mPositive) (Arithmetic.le_of_not_gt_direct mNegative)
        have mReading : AffineCut.reading true first last m = 0 := by rw [readingTrue, mZero]
        have parameter := crossing_parameter_of_zero first last a b true time aReading bReading.le mReading
        have same : m = p := by change Affine.line a (b - a) time = _; rw [parameter]
        have mNonnegative : 0 ≤ AffineCut.level first last m := by rw [mZero]
        have mNonpositive : AffineCut.level first last m ≤ 0 := by rw [mZero]
        have turn := continuationReading_rotate_one steps ⟨c, a, m⟩
        rw [original, inside m mNonnegative, outside m mNonpositive, turn, same]
        ring1
  cases side with
  | true => exact positive
  | false =>
      exact continuationReading_subdivide_false_of_true steps subdivide axis cut a b c time lower upper positive

/-- Subdivision is preserved when the third original vertex lies on the cut.

Both edge endpoints and the split parameter are arbitrary, including repeated
boundary points. The independently cut original and children use the same
suffix, whose all-input subdivision law is assumed. -/
theorem continuationReading_subdivide_third_boundary
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (cZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c = 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  have readingTrue (point : Canonical) : AffineCut.reading true first last point =
      AffineCut.level first last point := by
    rw [ClippedTriangle.reading_axis]
    cases axis with
    | x => exact (ClippedTriangle.level_x cut point).symm
    | y => exact (ClippedTriangle.level_y cut point).symm
  have positiveBound (point : Canonical) (h : 0 ≤ AffineCut.level first last point) :
      0 ≤ AffineCut.reading true first last point := by rw [readingTrue]; exact h
  have negativeBound (point : Canonical) (h : AffineCut.level first last point ≤ 0) :
      0 ≤ AffineCut.reading false first last point := by
    have reverse := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at reverse
    rw [reverse, readingTrue]
    have sign := Arithmetic.neg_le_neg_direct h
    have zero : -(0 : Rational) = 0 := by ring1
    rw [zero] at sign
    exact sign
  have cPositive : 0 ≤ AffineCut.level first last c := by rw [cZero]
  have cNegative : AffineCut.level first last c ≤ 0 := by rw [cZero]
  by_cases aPositive : 0 < AffineCut.level first last a
  · by_cases bNegative : AffineCut.level first last b < 0
    · exact continuationReading_subdivide_third_boundary_positive steps subdivide axis cut side a b c time
        aPositive bNegative cZero lower upper
    · have bPositive : 0 ≤ AffineCut.level first last b := Arithmetic.le_of_not_gt_direct bNegative
      exact continuationReading_subdivide_one_sided steps subdivide axis cut true side a b c time lower upper
        ⟨positiveBound a aPositive.le, positiveBound b bPositive, positiveBound c cPositive⟩
  · have aNegative : AffineCut.level first last a ≤ 0 := Arithmetic.le_of_not_gt_direct aPositive
    by_cases bPositive : 0 < AffineCut.level first last b
    · by_cases aStrict : AffineCut.level first last a < 0
      · exact continuationReading_subdivide_first_negative_side steps subdivide axis cut side a b c time
          aStrict bPositive.le cPositive lower upper
      · have aNonnegative : 0 ≤ AffineCut.level first last a := Arithmetic.le_of_not_gt_direct aStrict
        exact continuationReading_subdivide_one_sided steps subdivide axis cut true side a b c time lower upper
          ⟨positiveBound a aNonnegative, positiveBound b bPositive.le, positiveBound c cPositive⟩
    · have bNegative : AffineCut.level first last b ≤ 0 := Arithmetic.le_of_not_gt_direct bPositive
      exact continuationReading_subdivide_one_sided steps subdivide axis cut false side a b c time lower upper
        ⟨negativeBound a aNegative, negativeBound b bNegative, negativeBound c cNegative⟩

/-- One actual axis cut preserves every bounded edge subdivision through its suffix.

The original and children are independently cut, including endpoint and
boundary coincidences and degenerate triangles. The suffix subdivision law is
required for every triangle generated by these cuts. -/
theorem continuationReading_subdivide_one_cut
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ := by
  by_cases aZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a = 0
  · exact continuationReading_subdivide_first_boundary steps subdivide axis cut side a b c time aZero lower upper
  · by_cases bZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b = 0
    · exact continuationReading_subdivide_second_boundary steps subdivide axis cut side a b c time bZero lower upper
    · by_cases cZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c = 0
      · exact continuationReading_subdivide_third_boundary steps subdivide axis cut side a b c time cZero lower upper
      · exact continuationReading_subdivide_strict_vertices steps subdivide axis cut side a b c time
          aZero bZero cZero lower upper

/-- Every bounded affine edge split preserves the actual grid continuation reading.

Each original and child triangle executes the same ordered axis cuts through its
own clipping caches. Endpoints, repeated boundary vertices and degenerate
triangles are included. -/
theorem continuationReading_subdivide (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading steps ⟨a, b, c⟩ =
      continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩ := by
  induction steps generalizing a b c time with
  | nil => exact continuationReading_subdivide_empty a b c time
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      exact continuationReading_subdivide_one_cut rest (fun x y z t l u => ih x y z t l u)
        axis cut side a b c time lower upper

/-- A midpoint subdivision survives a genuinely crossing original x cut and every later cut.

The first vertex lies strictly outside the selected half-plane, the second lies
strictly inside it, and the third lies on the cut. The original cut retains its
computed intersection and repeated boundary occurrence; the two children are
cut independently before the same arbitrary suffix.
-/
theorem continuationReading_subdivide_crossing_midpoint
    (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    continuationReading ((.x, 0, true) :: steps) ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩ =
      continuationReading ((.x, 0, true) :: steps)
        ⟨⟨1, 0⟩, Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 2), ⟨0, 1⟩⟩ +
      continuationReading ((.x, 0, true) :: steps)
        ⟨Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 2), ⟨-1, 0⟩, ⟨0, 1⟩⟩ := by
  have middle : Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 2) = ⟨0, 0⟩ := by
    decide +kernel
  rw [middle]
  have firstZero : continuationReading ((.x, 0, true) :: steps) ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ = 0 := by
    apply continueCuts_opposite_zero
    intro item member
    cases member with
    | head =>
        refine ⟨?_, ?_, ?_⟩ <;> rw [AffineCut.reading_opposite, ClippedTriangle.reading_axis] <;>
          decide +kernel
    | tail _ impossible => nomatch impossible
  have secondInside : continuationReading ((.x, 0, true) :: steps) ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩ =
      continuationReading steps ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩ := by
    apply continueCuts_inside
    intro item member
    cases member with
    | head =>
        refine ⟨?_, ?_, ?_⟩ <;> rw [ClippedTriangle.reading_axis] <;> decide +kernel
    | tail _ impossible => nomatch impossible
  have shape := ClippedTriangle.polygons_first_negative .x 0 ⟨1, 0⟩ ⟨-1, 0⟩ ⟨0, 1⟩
    (ClippedTriangle.build .x 0 ⟨1, 0⟩ ⟨-1, 0⟩ ⟨0, 1⟩)
    (by rw [ClippedTriangle.level_x]; decide +kernel)
    (by rw [ClippedTriangle.level_x]; decide +kernel)
    (by rw [ClippedTriangle.level_x]; decide +kernel)
    (Or.inl (by rw [ClippedTriangle.level_x]; decide +kernel))
  have negativeReading (point : Canonical) :
      AffineCut.reading false (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) point =
        -(0 - point.re) := by
    have opposite := AffineCut.reading_opposite true (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) point
    change AffineCut.reading false (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) point = _ at opposite
    rw [ClippedTriangle.reading_axis] at opposite
    exact opposite
  have firstFraction : AffineCut.fraction
      (AffineCut.reading false (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) ⟨1, 0⟩)
      (AffineCut.reading false (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) ⟨-1, 0⟩) =
      (1 / 2 : Rational) := by
    rw [negativeReading ⟨1, 0⟩, negativeReading ⟨-1, 0⟩]
    change AffineCut.fraction 1 (-1) = (1 / 2 : Rational)
    have zero := AffineCut.fraction_zero (first := (1 : Rational)) (last := -1)
      (by decide +kernel) (by decide +kernel)
    have unit : (2 : Rational) * (1 / 2) = 1 := by decide +kernel
    calc
      AffineCut.fraction 1 (-1) = (2 * (1 / 2)) * AffineCut.fraction 1 (-1) := by
        rw [unit]
        ring1
      _ = (1 / 2) * (1 - (1 + AffineCut.fraction 1 (-1) * (-1 - 1))) := by ring1
      _ = 1 / 2 := by rw [zero]; ring1
  have lastFraction : AffineCut.fraction
      (AffineCut.reading false (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) ⟨1, 0⟩)
      (AffineCut.reading false (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) ⟨0, 1⟩) = 1 := by
    rw [negativeReading ⟨1, 0⟩, negativeReading ⟨0, 1⟩]
    change AffineCut.fraction 1 0 = 1
    have zero := AffineCut.fraction_zero (first := (1 : Rational)) (last := 0)
      (by decide +kernel) (by decide +kernel)
    calc
      AffineCut.fraction 1 0 = 1 - (1 + AffineCut.fraction 1 0 * (0 - 1)) := by ring1
      _ = 1 := by rw [zero]; ring1
  have pointFirst : ClippedTriangle.crossingPoint (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) false ⟨1, 0⟩ ⟨-1, 0⟩ = ⟨0, 0⟩ := by
    change ClippedTriangle.toPoint (Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) _) = _
    dsimp only [ClippedTriangle.toCanonical]
    rw [firstFraction]
    exact congrArg ClippedTriangle.toPoint middle
  have pointLast : ClippedTriangle.crossingPoint (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) false ⟨1, 0⟩ ⟨0, 1⟩ = ⟨0, 1⟩ := by
    change ClippedTriangle.toPoint (Affine.line ⟨1, 0⟩ (⟨0, 1⟩ - ⟨1, 0⟩) _) = _
    dsimp only [ClippedTriangle.toCanonical]
    rw [lastFraction, Affine.line_one]
    rfl
  rw [pointFirst, pointLast] at shape
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (fanCenter (selected true (ClippedTriangle.polygons
        (ClippedTriangle.build .x 0 ⟨1, 0⟩ ⟨-1, 0⟩ ⟨0, 1⟩))))
        (selected true (ClippedTriangle.polygons
          (ClippedTriangle.build .x 0 ⟨1, 0⟩ ⟨-1, 0⟩ ⟨0, 1⟩))) ++ [])) = _
  rw [shape]
  change CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (ClippedTriangle.toPoint ⟨0, 0⟩)
        [ClippedTriangle.toPoint ⟨0, 0⟩, ClippedTriangle.toPoint ⟨-1, 0⟩,
          ClippedTriangle.toPoint ⟨0, 1⟩, ClippedTriangle.toPoint ⟨0, 1⟩] ++ [])) = _
  rw [List.append_nil, continueCuts_quadrilateral_fan]
  change CoordinateFan.areaSum (continueCuts steps ([⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩] ++
      [⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩])) = _
  rw [continueCuts_area_append]
  have degenerate : continuationReading steps ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩ = 0 := by
    apply continuationReading_zero
    dsimp only [coordinateTriangleArea]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change continuationReading steps ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩ +
    continuationReading steps ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩ = _
  rw [degenerate, firstZero, secondInside]
  ring1

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
