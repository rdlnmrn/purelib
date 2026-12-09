module

public import Purelib.Geometry.Rational.Polygon.Boundary
public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine.Segment.Graph
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Approaching an original rational ray intersection

Positive ray parameters admit strictly earlier points within any positive
squared-distance allowance. An original boundary with no earlier meeting
misses their complete query segments. Before a transverse edge meeting,
those same earlier points have nonzero reading on the original edge line.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Boundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine

variable {count : Nat}

/-- Every positive ray parameter has an earlier positive point within any positive squared-distance allowance.

A half-parameter cap leaves a positive original ray parameter. The same
minimum pays the owned displacement request in the quarter-turned
direction, whose original collar offset is exactly that earlier point.
-/
theorem exists_before_close (query direction : Canonical) {time allowance : Fraction.Rational}
    (timePositive : 0 < time) (allowancePositive : 0 < allowance) :
    ∃ earlier : Fraction.Rational, (0 < earlier ∧ earlier < time) ∧
      Norm.Basic.normSq (line query direction earlier - line query direction time) < allowance := by
  let turned : Canonical := ⟨direction.im, -direction.re⟩
  let delta := min (time / 2) (Collar.displacementRequest turned allowance)
  have deltaPositive : 0 < delta := Basic.lt_min
    (Field.div_pos_direct timePositive (by decide))
    (Collar.displacementRequest_positive turned allowancePositive)
  have halfLess := Field.half_lt_self timePositive
  have deltaLess : delta < time :=
    ⟨Basic.le_trans _ _ _ (Basic.min_le_left _ _) halfLess.1,
      fun reverse => halfLess.2 (Basic.le_trans _ _ _ reverse (Basic.min_le_left _ _))⟩
  have earlierPositive := Arithmetic.sub_pos_direct deltaLess
  have earlierLess : time - delta < time := by
    apply Arithmetic.lt_of_sub_pos_direct
    have displacement : time - (time - delta) = delta := by ring1
    rewrite [displacement]
    exact deltaPositive
  refine ⟨time - delta, ⟨earlierPositive, earlierLess⟩, ?_⟩
  have pointRead : line query direction (time - delta) =
      Collar.point (line query direction time) turned delta := by
    rewrite [Collar.point_read]
    apply Basic.ext <;>
      simp only [line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im, turned] <;> ring1
  rewrite [pointRead]
  exact Collar.point_close _ turned deltaPositive (Basic.min_le_right _ _)

/-- Positive meetings excluded up to the endpoint exclude its whole original query segment. -/
private theorem segment_disjoint_of_bounded_ray (positive : 0 < count)
    (coordinates : Fin count → Canonical) (query direction : Canonical) {lastTime : Fraction.Rational}
    (lastPositive : 0 < lastTime)
    (off : ∀ (edge : Fin count) (sourceTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → point positive coordinates edge sourceTime ≠ query)
    (rayApart : ∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime → rayTime ≤ lastTime →
        point positive coordinates edge sourceTime ≠ line query direction rayTime)
    (edge : Fin count) (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    point positive coordinates edge sourceTime ≠
      line query (line query direction lastTime - query) queryTime := by
  intro meeting
  have composition : line query (line query direction lastTime - query) queryTime =
      line query direction (queryTime * lastTime) := by
    apply Basic.ext <;>
      simp only [line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  rewrite [composition] at meeting
  by_cases zero : queryTime = 0
  · have initial := off edge sourceTime sourceUnit
    apply initial
    simpa only [zero, Fraction.Field.zero_mul_direct, line_zero] using meeting
  · have queryPositive : 0 < queryTime :=
      ⟨queryUnit.1, fun reverse => zero (Basic.le_antisymm _ _ reverse queryUnit.1)⟩
    have rayPositive := Arithmetic.mul_pos_direct queryPositive lastPositive
    have rayBound : queryTime * lastTime ≤ lastTime := by
      have multiplied := Arithmetic.mul_le_mul_of_nonneg_right_direct queryUnit.2 lastPositive.1
      simpa only [Fraction.Field.one_mul] using multiplied
    exact rayApart edge sourceTime (queryTime * lastTime) sourceUnit rayPositive rayBound meeting

/-- Absence of positive ray meetings excludes the whole segment to any positive ray endpoint. -/
theorem segment_disjoint_of_no_positive_hit (positive : 0 < count)
    (coordinates : Fin count → Canonical) (query direction : Canonical) {farTime : Fraction.Rational}
    (farPositive : 0 < farTime)
    (off : ∀ (edge : Fin count) (sourceTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → point positive coordinates edge sourceTime ≠ query)
    (noPositive : ∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime →
        point positive coordinates edge sourceTime ≠ line query direction rayTime)
    (edge : Fin count) (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    point positive coordinates edge sourceTime ≠
      line query (line query direction farTime - query) queryTime :=
  segment_disjoint_of_bounded_ray positive coordinates query direction farPositive off
    (fun original source ray unit positiveRay _bounded => noPositive original source ray unit positiveRay)
    edge sourceTime queryTime sourceUnit queryUnit

/-- Every earlier positive endpoint gives a complete boundary-disjoint query segment before the original hit.

The original exclusion applies to all positive parameters below the hit.
Every segment point has parameter at most its earlier endpoint; parameter
zero uses the retained apartness of the original query instead.
-/
theorem segment_before_disjoint (positive : 0 < count) (coordinates : Fin count → Canonical)
    (query direction : Canonical) {time earlier : Fraction.Rational}
    (off : ∀ (edge : Fin count) (sourceTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → point positive coordinates edge sourceTime ≠ query)
    (before : ∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime → rayTime < time →
        point positive coordinates edge sourceTime ≠ line query direction rayTime)
    (earlierBounds : 0 < earlier ∧ earlier < time)
    (edge : Fin count) (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    point positive coordinates edge sourceTime ≠
      line query (line query direction earlier - query) queryTime := by
  apply segment_disjoint_of_bounded_ray positive coordinates query direction earlierBounds.1 off
    (edge := edge) (sourceTime := sourceTime) (queryTime := queryTime)
    (sourceUnit := sourceUnit) (queryUnit := queryUnit)
  intro original source ray unit rayPositive bounded
  have strict : ray < time :=
    ⟨Basic.le_trans _ _ _ bounded earlierBounds.2.1,
      fun reverse => earlierBounds.2.2 (Basic.le_trans _ _ _ reverse bounded)⟩
  exact before original source ray unit rayPositive strict

/-- Every strictly earlier ray point has nonzero side reading on an originally transverse hit edge.

The endpoint graph readings have opposite strict signs at the original
closed-edge meeting. Their nonzero difference is the slope of the edge's
side reading along the ray, so its only zero occurs at that same hit time.
-/
theorem side_nonzero_before_hit (positive : 0 < count) (coordinates : Fin count → Canonical)
    (query direction : Canonical) (edge : Fin count) {sourceTime time earlier : Fraction.Rational}
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1)
    (meeting : point positive coordinates edge sourceTime = line query direction time)
    (firstApart : Triangle.determinant query (query + direction) (coordinates edge) ≠ 0)
    (lastApart : Triangle.determinant query (query + direction)
      (coordinates (Successor.cyclicSuccessor positive edge)) ≠ 0)
    (earlierLess : earlier < time) :
    Triangle.determinant (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
      (line query direction earlier) ≠ 0 := by
  let first := coordinates edge
  let last := coordinates (Successor.cyclicSuccessor positive edge)
  let firstReading := Triangle.determinant query (query + direction) first
  let lastReading := Triangle.determinant query (query + direction) last
  have opposite : (0 < firstReading ∧ lastReading < 0) ∨ (firstReading < 0 ∧ 0 < lastReading) :=
    Segment.opposite_sides_of_meeting query direction first last firstApart lastApart sourceTime time sourceUnit meeting
  have differenceNonzero : firstReading - lastReading ≠ 0 := by
    intro zero
    have same : firstReading = lastReading := by
      calc
        firstReading = (firstReading - lastReading) + lastReading := by ring1
        _ = lastReading := by
          rewrite [zero]
          ring1
    rcases opposite with leftPositive | rightPositive
    · apply leftPositive.1.2
      rewrite [same]
      exact leftPositive.2.1
    · apply rightPositive.2.2
      rewrite [← same]
      exact rightPositive.1.1
  have sourceZero : Triangle.determinant first last (point positive coordinates edge sourceTime) = 0 := by
    change Triangle.determinant first last (line first (last - first) sourceTime) = 0
    simp only [Triangle.determinant, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have hitZero : Triangle.determinant first last (line query direction time) = 0 :=
    (congrArg (Triangle.determinant first last) meeting).symm.trans sourceZero
  have reading : Triangle.determinant first last (line query direction earlier) =
      Triangle.determinant first last (line query direction time) +
        (earlier - time) * (firstReading - lastReading) := by
    simp only [firstReading, lastReading, Triangle.determinant, line,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  intro zero
  have productNonzero := Fraction.Field.mul_ne_zero_direct
    (Arithmetic.sub_neg_direct earlierLess).ne differenceNonzero
  apply productNonzero
  have productZero := reading.symm.trans zero
  rewrite [hitZero] at productZero
  simpa only [Fraction.Field.zero_add] using productZero

end Purelib.Geometry.Rational.Polygon.Boundary
