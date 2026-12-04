module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Neighborhood
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Sampled segment neighborhoods

The original segment is sampled at all nodes of the same unit grid. Each sample
contributes the 49 bounded original square indices around its selected square.
The list preserves repeated indices, has linear length, and includes every
closed square met by a segment whose endpoints lie in the closed unit square.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Approximation.Rational.Grid
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction.Order

/-- One-mesh coordinate proximity bounds the corresponding original indices by two cells. -/
private theorem coordinate_index_le {n : Nat} (positive : 0 < n) (first last : Fin n)
    (x y : Rational) (firstLower : lower first ≤ x) (lastUpper : y ≤ upper last)
    (close : x ≤ y + 1 / (n : Rational)) : first.val ≤ last.val + 2 := by
  have meshPositive : (0 : Rational) < 1 / (n : Rational) :=
    Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)
  have translated := Arithmetic.add_le_add_right_direct lastUpper (1 / (n : Rational))
  have bound : (first.val : Rational) * (1 / (n : Rational)) ≤
      ((last.val + 2 : Nat) : Rational) * (1 / (n : Rational)) := by
    calc
      _ = lower first := (lower_eq_mesh first).symm
      _ ≤ x := firstLower
      _ ≤ y + 1 / (n : Rational) := close
      _ ≤ upper last + 1 / (n : Rational) := translated
      _ = _ := by
        rewrite [upper_eq_mesh, Fraction.Cast.natCast_add_direct,
          Fraction.Cast.natCast_add_direct]
        norm_num1
        ring1
  have castBound : (first.val : Rational) ≤ ((last.val + 2 : Nat) : Rational) :=
    Arithmetic.le_of_mul_le_mul_right_direct bound meshPositive
  exact Fraction.Cast.Order.natCast_le_iff_direct.mp castBound

/-- Squares containing points at most one mesh apart in each coordinate have nearby indices. -/
theorem near_of_contains_close {n : Nat} (positive : 0 < n) (first last : Index n)
    (x y : Point Rational) (firstContains : Contains first x) (lastContains : Contains last y)
    (xForward : x.x ≤ y.x + 1 / (n : Rational))
    (xBackward : y.x ≤ x.x + 1 / (n : Rational))
    (yForward : x.y ≤ y.y + 1 / (n : Rational))
    (yBackward : y.y ≤ x.y + 1 / (n : Rational)) : Near first last := by
  have a := coordinate_index_le positive first.1 last.1 x.x y.x firstContains.1 lastContains.2.1 xForward
  have b := coordinate_index_le positive last.1 first.1 y.x x.x lastContains.1 firstContains.2.1 xBackward
  have c := coordinate_index_le positive first.2 last.2 x.y y.y firstContains.2.2.1 lastContains.2.2.2 yForward
  have d := coordinate_index_le positive last.2 first.2 y.y x.y lastContains.2.2.1 firstContains.2.2.2 yBackward
  exact ⟨by omega0, by omega0, by omega0, by omega0⟩

/-- Unit-bounded endpoint coordinates preserve a two-sided parameter proximity bound. -/
private theorem affine_close (first last t s mesh : Rational)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (forward : t ≤ s + mesh) (backward : s ≤ t + mesh) :
    (1 - t) * first + t * last ≤ (1 - s) * first + s * last + mesh := by
  by_cases order : s ≤ t
  · have gapNonnegative : 0 ≤ t - s := Arithmetic.sub_nonneg_direct order
    have lower := Arithmetic.mul_nonneg_direct gapNonnegative firstInside.1
    have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct lastInside.2 gapNonnegative
    have difference := Arithmetic.sub_le_sub_direct upper lower
    have gapBound : t - s ≤ mesh := (Arithmetic.sub_le_iff_le_add_direct).mpr
      (forward.trans_eq (by ring1))
    have step : (t - s) * last - (t - s) * first ≤ mesh := by
      calc
        _ ≤ (t - s) * 1 - 0 := difference
        _ = t - s := by ring1
        _ ≤ mesh := gapBound
    have translated := Arithmetic.add_le_add_right_direct step ((1 - s) * first + s * last)
    exact (show (1 - t) * first + t * last =
      ((t - s) * last - (t - s) * first) + ((1 - s) * first + s * last) by ring1).trans_le
        (translated.trans_eq (by ring1))
  · have reverse : t ≤ s := (Arithmetic.lt_of_not_ge_direct order).le
    have gapNonnegative : 0 ≤ s - t := Arithmetic.sub_nonneg_direct reverse
    have lower := Arithmetic.mul_nonneg_direct gapNonnegative lastInside.1
    have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct firstInside.2 gapNonnegative
    have difference := Arithmetic.sub_le_sub_direct upper lower
    have gapBound : s - t ≤ mesh := (Arithmetic.sub_le_iff_le_add_direct).mpr
      (backward.trans_eq (by ring1))
    have step : (s - t) * first - (s - t) * last ≤ mesh := by
      calc
        _ ≤ (s - t) * 1 - 0 := difference
        _ = s - t := by ring1
        _ ≤ mesh := gapBound
    have translated := Arithmetic.add_le_add_right_direct step ((1 - s) * first + s * last)
    exact (show (1 - t) * first + t * last =
      ((s - t) * first - (s - t) * last) + ((1 - s) * first + s * last) by ring1).trans_le
        (translated.trans_eq (by ring1))

/-- The actual affine point between the supplied rational endpoints. -/
@[expose] def segmentPoint (first last : Point Rational) (time : Rational) : Point Rational :=
  Point.Affine.affineCombination (1 - time) first time last

/-- The original selected square at each node of the segment's unit-parameter grid. -/
@[expose] def segmentSamples {n : Nat} (positive : 0 < n)
    (first last : Point Rational) : List (Index n) :=
  List.ofFn fun node : Fin (n + 1) =>
    squareContaining positive (segmentPoint first last (Unit.node n node))

/-- The original bounded square indices within three cells of each sampled square.

Clamping and overlapping neighborhoods retain their repeated occurrences.
-/
@[expose] def segmentCandidates {n : Nat} (positive : 0 < n)
    (first last : Point Rational) : List (Index n) :=
  (segmentSamples positive first last).flatMap fun center => offsets.map fun offset =>
    (shifted positive center.1 offset.1, shifted positive center.2 offset.2)

/-- Every sampled square's radius-three neighborhood appears in the candidate list. -/
theorem mem_segmentCandidates_of_near {n : Nat} (positive : 0 < n)
    (first last : Point Rational) (node : Fin (n + 1)) (target : Index n)
    (near : Near (squareContaining positive (segmentPoint first last (Unit.node n node))) target) :
    target ∈ segmentCandidates positive first last := by
  obtain ⟨horizontal, horizontalEq⟩ := shifted_complete positive _ target.1 near.2.1 near.1
  obtain ⟨vertical, verticalEq⟩ := shifted_complete positive _ target.2 near.2.2.2 near.2.2.1
  apply Flatten.mem_flatMap.mpr
  refine ⟨_, OfFn.Basic.mem_ofFn.mpr ⟨node, rfl⟩, ?_⟩
  apply Map.mem_map.mpr
  exact ⟨(horizontal, vertical), mem_offsets _, Prod.ext horizontalEq verticalEq⟩

/-- Every original closed square containing an actual bounded affine segment point is retained.

The nearest original parameter-grid node is within half a mesh. Unit-square
endpoint bounds transfer that estimate to both affine coordinates; the closed
square bounds then place the target within the retained index neighborhood.
-/
theorem mem_segmentCandidates_of_contains {n : Nat} (positive : 0 < n)
    (first last : Point Rational)
    (firstX : 0 ≤ first.x ∧ first.x ≤ 1) (firstY : 0 ≤ first.y ∧ first.y ≤ 1)
    (lastX : 0 ≤ last.x ∧ last.x ≤ 1) (lastY : 0 ≤ last.y ∧ last.y ≤ 1)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) (target : Index n)
    (contains : Contains target (segmentPoint first last time)) :
    target ∈ segmentCandidates positive first last := by
  let node := Unit.nearestIndex time positive inside
  let sample := Unit.node n node
  have sampleInside : 0 ≤ sample ∧ sample ≤ 1 := Unit.node_bounds positive node
  have sampleX : 0 ≤ (segmentPoint first last sample).x ∧
      (segmentPoint first last sample).x ≤ 1 := by
    have bound := Purelib.Geometry.Rational.Box.coordinate_between
      (lower := (0 : Rational)) (upper := 1) firstX lastX sampleInside
    change 0 ≤ (1 - sample) * first.x + sample * last.x ∧
      (1 - sample) * first.x + sample * last.x ≤ 1
    have equal : (1 - sample) * first.x + sample * last.x =
        first.x + sample * (last.x - first.x) := by ring1
    rw [equal]
    exact bound
  have sampleY : 0 ≤ (segmentPoint first last sample).y ∧
      (segmentPoint first last sample).y ≤ 1 := by
    have bound := Purelib.Geometry.Rational.Box.coordinate_between
      (lower := (0 : Rational)) (upper := 1) firstY lastY sampleInside
    change 0 ≤ (1 - sample) * first.y + sample * last.y ∧
      (1 - sample) * first.y + sample * last.y ≤ 1
    have equal : (1 - sample) * first.y + sample * last.y =
        first.y + sample * (last.y - first.y) := by ring1
    rw [equal]
    exact bound
  have nearest := Unit.nearestIndex_covers time positive inside
  have halfMesh : (1 / 2 : Rational) / (n : Rational) ≤ 1 / (n : Rational) :=
    Field.divide_mono (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)
  have forward : time ≤ sample + 1 / (n : Rational) := by
    calc
      time ≤ sample + (1 / 2 : Rational) / (n : Rational) := nearest.2
      _ = (1 / 2 : Rational) / (n : Rational) + sample := by ring1
      _ ≤ 1 / (n : Rational) + sample := Arithmetic.add_le_add_right_direct halfMesh sample
      _ = sample + 1 / (n : Rational) := by ring1
  have backward : sample ≤ time + 1 / (n : Rational) := by
    have half := (Arithmetic.sub_le_iff_le_add_direct).mp nearest.1
    calc
      sample ≤ time + (1 / 2 : Rational) / (n : Rational) := half
      _ = (1 / 2 : Rational) / (n : Rational) + time := by ring1
      _ ≤ 1 / (n : Rational) + time := Arithmetic.add_le_add_right_direct halfMesh time
      _ = time + 1 / (n : Rational) := by ring1
  have sampleContains := squareContaining_contains positive (segmentPoint first last sample) sampleX sampleY
  apply mem_segmentCandidates_of_near positive first last node target
  apply near_of_contains_close positive _ target (segmentPoint first last sample)
    (segmentPoint first last time) sampleContains contains
  · exact affine_close first.x last.x sample time _ firstX lastX backward forward
  · exact affine_close first.x last.x time sample _ firstX lastX forward backward
  · exact affine_close first.y last.y sample time _ firstY lastY backward forward
  · exact affine_close first.y last.y time sample _ firstY lastY forward backward

/-- The candidate list has exactly 49 occurrences for each of the `n + 1` samples. -/
theorem segmentCandidates_length {n : Nat} (positive : 0 < n)
    (first last : Point Rational) :
    (segmentCandidates positive first last).length = (n + 1) * 49 := by
  unfold segmentCandidates segmentSamples
  rewrite [Flatten.length_flatMap_map, OfFn.Basic.length_ofFn, offsets_length]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
