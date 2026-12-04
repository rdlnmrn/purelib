module

public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Plane.Point.Determinant
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Strict boxes and triangle segments

The affine segment between two strict box points remains in the same strict
box, including both endpoints. Coordinates are those of the original plane
points and the original rational box.
-/

public section

namespace Purelib.Geometry.Triangles.BoxSeparation

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)

/-- Regard the original plane coordinates as a rational box query. -/
@[expose] def boxPoint (point : Point Fraction.Rational) : Purelib.Data.Gaussian.Basic.Canonical :=
  ⟨point.x, point.y⟩

/-- The closed affine segment between two strict box points remains strictly inside.

The original parameter includes zero and one, and the endpoints may coincide.
The proof applies the finite interval law to each original coordinate.
-/
theorem strict_segment (box : Box) (first last : Point Fraction.Rational)
    (firstInside : box.StrictContains (boxPoint first))
    (lastInside : box.StrictContains (boxPoint last))
    (time : Fraction.Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    box.StrictContains (boxPoint (Affine.affineCombination (1 - time) first time last)) := by
  have coordinate (low high a b : Fraction.Rational)
      (aLow : low < a) (aHigh : a < high) (bLow : low < b) (bHigh : b < high) :
      low < (1 - time) * a + time * b ∧ (1 - time) * a + time * b < high := by
    have bounds := Purelib.Geometry.Rational.Box.coordinate_between
      (lower := min a b) (upper := max a b)
      ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
      ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ ⟨lower, upper⟩
    have value : a + time * (b - a) = (1 - time) * a + time * b := by ring1
    exact ⟨((Basic.lt_min aLow bLow).trans_le bounds.1).trans_eq value,
      (value.symm.trans_le bounds.2).trans_lt (Basic.max_lt aHigh bHigh)⟩
  have horizontal := coordinate box.xLower box.xUpper first.x last.x
    firstInside.1 firstInside.2.1 lastInside.1 lastInside.2.1
  have vertical := coordinate box.yLower box.yUpper first.y last.y
    firstInside.2.2.1 firstInside.2.2.2 lastInside.2.2.1 lastInside.2.2.2
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- First unit-interval time when a nonnegative scalar would reach a negative target. -/
private def coordinateStop (initial final : Fraction.Rational) : Fraction.Rational :=
  if final < 0 then initial / (initial - final) else 1

/-- A negative target makes the original scalar decrement strictly positive. -/
private theorem decrement_positive (initial final : Fraction.Rational)
    (initialNonnegative : 0 ≤ initial) (finalNegative : final < 0) : 0 < initial - final := by
  have negativeFinal : 0 < 0 - final := Arithmetic.sub_pos_direct finalNegative
  have total := Arithmetic.add_pos_of_nonneg_of_pos_direct initialNonnegative negativeFinal
  exact total.trans_eq (by ring1)

/-- The scalar stop lies in the closed unit interval, including an initial zero. -/
private theorem coordinateStop_bounds (initial final : Fraction.Rational)
    (initialNonnegative : 0 ≤ initial) : 0 ≤ coordinateStop initial final ∧ coordinateStop initial final ≤ 1 := by
  by_cases negative : final < 0
  · have positive := decrement_positive initial final initialNonnegative negative
    have negNonnegative := (Arithmetic.sub_pos_direct negative).le
    have shifted := Arithmetic.add_le_add_right_direct negNonnegative initial
    have bound : initial ≤ 1 * (initial - final) := by
      apply (show initial = 0 + initial by ring1).trans_le
      exact shifted.trans_eq (by ring1)
    unfold coordinateStop
    rw [ite_eq_left negative]
    exact ⟨Field.div_nonneg_direct initialNonnegative positive.le, (Field.div_le_iff_pos positive).mpr bound⟩
  · unfold coordinateStop
    rw [ite_eq_right negative]
    exact ⟨by decide, Basic.le_refl _⟩

/-- Every earlier bounded time retains a nonnegative original interpolated scalar. -/
private theorem coordinateStop_nonnegative (initial final time : Fraction.Rational)
    (initialNonnegative : 0 ≤ initial) (timeNonnegative : 0 ≤ time)
    (bounded : time ≤ coordinateStop initial final) :
    0 ≤ (1 - time) * initial + time * final := by
  by_cases negative : final < 0
  · have positive := decrement_positive initial final initialNonnegative negative
    have bound : time ≤ initial / (initial - final) := by
      simpa only [coordinateStop, ite_eq_left negative] using bounded
    have scaled := (Field.le_div_iff_pos positive).mp bound
    have remaining := Arithmetic.sub_nonneg_direct scaled
    exact remaining.trans_eq (by ring1)
  · have finalNonnegative : 0 ≤ final := Arithmetic.le_of_not_gt_direct negative
    have timeOne : time ≤ 1 := bounded.trans (coordinateStop_bounds initial final initialNonnegative).2
    exact Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct timeOne) initialNonnegative)
      (Arithmetic.mul_nonneg_direct timeNonnegative finalNonnegative)

/-- A negative target makes the original scalar exactly zero at its computed stop. -/
private theorem coordinateStop_zero (initial final : Fraction.Rational)
    (initialNonnegative : 0 ≤ initial) (finalNegative : final < 0) :
    (1 - coordinateStop initial final) * initial + coordinateStop initial final * final = 0 := by
  have positive := decrement_positive initial final initialNonnegative finalNegative
  have cancel := Fraction.Field.div_mul_cancel_of_ne initial (initial - final) positive.ne'
  unfold coordinateStop
  rw [ite_eq_left finalNegative]
  calc
    _ = initial - (initial / (initial - final)) * (initial - final) := by ring1
    _ = initial - initial := by rw [cancel]
    _ = 0 := by ring1

/-- A negative target is reached strictly after the first zero of its scalar interpolation. -/
private theorem coordinateStop_lt_one (initial final : Fraction.Rational)
    (initialNonnegative : 0 ≤ initial) (finalNegative : final < 0) : coordinateStop initial final < 1 := by
  refine ⟨(coordinateStop_bounds initial final initialNonnegative).2, ?_⟩
  intro reverse
  have last := coordinateStop_nonnegative initial final 1 initialNonnegative (by decide) reverse
  apply finalNegative.2
  exact last.trans_eq (by ring1)

/-- A stop strictly before the endpoint identifies an actual zero of the original scalar. -/
private theorem coordinateStop_zero_of_lt_one (initial final : Fraction.Rational)
    (initialNonnegative : 0 ≤ initial) (before : coordinateStop initial final < 1) :
    (1 - coordinateStop initial final) * initial + coordinateStop initial final * final = 0 := by
  by_cases negative : final < 0
  · exact coordinateStop_zero initial final initialNonnegative negative
  · have stopOne : coordinateStop initial final = 1 := by
      unfold coordinateStop
      rw [ite_eq_right negative]
    rw [stopOne] at before
    exact (before.2 (Basic.le_refl _)).elim

/-- A zero third barycentric weight reads the same point on the first original edge. -/
private theorem edge_of_last_weight_zero (p a b c : Point Fraction.Rational)
    (u v w : Fraction.Rational) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (sum : u + v + w = 1)
    (reading : Affine.affineCombinationThree u a v b w c = p) (zero : w = 0) :
    ∃ t : Fraction.Rational, 0 ≤ t ∧ t ≤ 1 ∧ Affine.affineCombination (1 - t) a t b = p := by
  have uv : u + v = 1 := by simpa only [zero, add_zero] using sum
  have uEq : u = 1 - v := by
    calc
      u = (u + v) - v := by ring1
      _ = 1 - v := by rw [uv]
  refine ⟨v, hv, ?_, ?_⟩
  · apply Arithmetic.le_of_sub_nonneg_direct
    rw [← uEq]
    exact hu
  · apply Eq.trans _ reading
    rw [uEq, zero]
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- Any zero original barycentric weight places the point on one of the three original bounded edges.

The original weights, vertices and point are retained. The claim includes
coincident vertices and edge endpoints and assumes no nonzero triangle area.
-/
theorem edge_of_zero_weight (p a b c : Point Fraction.Rational) (u v w : Fraction.Rational)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sum : u + v + w = 1)
    (reading : Affine.affineCombinationThree u a v b w c = p)
    (zero : u = 0 ∨ v = 0 ∨ w = 0) :
    ∃ t : Fraction.Rational, 0 ≤ t ∧ t ≤ 1 ∧
      (Affine.affineCombination (1 - t) a t b = p ∨
       Affine.affineCombination (1 - t) b t c = p ∨
       Affine.affineCombination (1 - t) c t a = p) := by
  rcases zero with first | second | third
  · have rotatedSum : v + w + u = 1 := (show v + w + u = u + v + w by ring1).trans sum
    have rotatedReading : Affine.affineCombinationThree v b w c u a = p := by
      apply Eq.trans _ reading
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
    obtain ⟨t, ht, htOne, edge⟩ := edge_of_last_weight_zero p b c a v w u hv hw
      rotatedSum rotatedReading first
    exact ⟨t, ht, htOne, Or.inr (Or.inl edge)⟩
  · have rotatedSum : w + u + v = 1 := (show w + u + v = u + v + w by ring1).trans sum
    have rotatedReading : Affine.affineCombinationThree w c u a v b = p := by
      apply Eq.trans _ reading
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
    obtain ⟨t, ht, htOne, edge⟩ := edge_of_last_weight_zero p c a b w u v hw hu
      rotatedSum rotatedReading second
    exact ⟨t, ht, htOne, Or.inr (Or.inr edge)⟩
  · obtain ⟨t, ht, htOne, edge⟩ := edge_of_last_weight_zero p a b c u v w hu hv sum reading third
    exact ⟨t, ht, htOne, Or.inl edge⟩

/-- Displayed affine coordinates of an outside point give a finite exit through an original edge.

The target weights may be signed but reconstruct the actual outside point and
sum to one. The minimum of the three rational coordinate stops retains the
first vanishing original weight, including ties and zero starting weights.
No nonzero area or orientation hypothesis is used.
-/
theorem segment_exit_of_affine_coordinates (p q a b c : Point Fraction.Rational)
    (u v w x y z : Fraction.Rational)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sum : u + v + w = 1)
    (pReading : Affine.affineCombinationThree u a v b w c = p)
    (targetSum : x + y + z = 1)
    (qReading : Affine.affineCombinationThree x a y b z c = q)
    (outside : ¬ LiesOnTriangle q a b c) :
    ∃ s t : Fraction.Rational, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) a t b ∨
       Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) b t c ∨
       Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) c t a) := by
  let firstStop := coordinateStop u x
  let secondStop := coordinateStop v y
  let thirdStop := coordinateStop w z
  let time := min firstStop (min secondStop thirdStop)
  have firstBounds := coordinateStop_bounds u x hu
  have secondBounds := coordinateStop_bounds v y hv
  have thirdBounds := coordinateStop_bounds w z hw
  have lower : 0 ≤ time := Basic.le_min firstBounds.1 (Basic.le_min secondBounds.1 thirdBounds.1)
  have firstBound : time ≤ firstStop := Basic.min_le_left _ _
  have secondBound : time ≤ secondStop := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have thirdBound : time ≤ thirdStop := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have upper : time ≤ 1 := firstBound.trans firstBounds.2
  have negative : x < 0 ∨ y < 0 ∨ z < 0 := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · by_cases hz : 0 ≤ z
        · exact (outside (LiesOnTriangle.ofWeights q a b c x y z hx hy hz targetSum qReading)).elim
        · exact Or.inr (Or.inr (Arithmetic.lt_of_not_ge_direct hz))
      · exact Or.inr (Or.inl (Arithmetic.lt_of_not_ge_direct hy))
    · exact Or.inl (Arithmetic.lt_of_not_ge_direct hx)
  have before : time < 1 := by
    rcases negative with hx | hy | hz
    · exact firstBound.trans_lt (coordinateStop_lt_one u x hu hx)
    · exact secondBound.trans_lt (coordinateStop_lt_one v y hv hy)
    · exact thirdBound.trans_lt (coordinateStop_lt_one w z hw hz)
  have selected : time = firstStop ∨ time = secondStop ∨ time = thirdStop := by
    rcases Basic.le_total firstStop (min secondStop thirdStop) with h | h
    · exact Or.inl (Basic.min_eq_left h)
    · have firstEq : time = min secondStop thirdStop := Basic.min_eq_right h
      rcases Basic.le_total secondStop thirdStop with h₂ | h₂
      · exact Or.inr (Or.inl (firstEq.trans (Basic.min_eq_left h₂)))
      · exact Or.inr (Or.inr (firstEq.trans (Basic.min_eq_right h₂)))
  let firstWeight := (1 - time) * u + time * x
  let secondWeight := (1 - time) * v + time * y
  let thirdWeight := (1 - time) * w + time * z
  have firstNonnegative : 0 ≤ firstWeight := coordinateStop_nonnegative u x time hu lower firstBound
  have secondNonnegative : 0 ≤ secondWeight := coordinateStop_nonnegative v y time hv lower secondBound
  have thirdNonnegative : 0 ≤ thirdWeight := coordinateStop_nonnegative w z time hw lower thirdBound
  have zero : firstWeight = 0 ∨ secondWeight = 0 ∨ thirdWeight = 0 := by
    rcases selected with first | second | third
    · have beforeFirst : coordinateStop u x < 1 := by
        change firstStop < 1
        rw [← first]
        exact before
      left
      change (1 - time) * u + time * x = 0
      rw [first]
      exact coordinateStop_zero_of_lt_one u x hu beforeFirst
    · have beforeSecond : coordinateStop v y < 1 := by
        change secondStop < 1
        rw [← second]
        exact before
      right; left
      change (1 - time) * v + time * y = 0
      rw [second]
      exact coordinateStop_zero_of_lt_one v y hv beforeSecond
    · have beforeThird : coordinateStop w z < 1 := by
        change thirdStop < 1
        rw [← third]
        exact before
      right; right
      change (1 - time) * w + time * z = 0
      rw [third]
      exact coordinateStop_zero_of_lt_one w z hw beforeThird
  have weightsSum : firstWeight + secondWeight + thirdWeight = 1 := by
    dsimp only [firstWeight, secondWeight, thirdWeight]
    calc
      _ = (1 - time) * (u + v + w) + time * (x + y + z) := by ring1
      _ = 1 := by rw [sum, targetSum]; ring1
  have reading : Affine.affineCombinationThree firstWeight a secondWeight b thirdWeight c =
      Affine.affineCombination (1 - time) p time q := by
    rw [← pReading, ← qReading]
    apply Point.ext <;> dsimp only [firstWeight, secondWeight, thirdWeight,
      Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
  obtain ⟨t, ht, htOne, edge⟩ := edge_of_zero_weight _ a b c firstWeight secondWeight thirdWeight
    firstNonnegative secondNonnegative thirdNonnegative weightsSum reading zero
  exact ⟨time, t, lower, upper, ht, htOne, edge.elim (fun e => Or.inl e.symm)
    (fun h => h.elim (fun e => Or.inr (Or.inl e.symm)) (fun e => Or.inr (Or.inr e.symm)))⟩

/-- A positively oriented original corner provides affine coordinates for every plane point. -/
private theorem affine_coordinates_positive (q a b c : Point Fraction.Rational)
    (positive : 0 < positionDeterminant (displacement c a) (displacement c b)) :
    ∃ x y z : Fraction.Rational, x + y + z = 1 ∧
      Affine.affineCombinationThree x a y b z c = q := by
  let area := positionDeterminant (displacement c a) (displacement c b)
  let direction := displacement c q
  let coordinates := LiesOnTriangle.cornerCoordinates (displacement c a) (displacement c b) direction area
  have original : q = ⟨c.x + 1 * direction.x, c.y + 1 * direction.y⟩ := by
    apply Point.ext <;> dsimp only [direction, displacement] <;> ring1
  have readback := LiesOnTriangle.corner_ray_readback c a b direction area positive rfl coordinates rfl 1 q original
  refine ⟨coordinates.x, coordinates.y, 1 - coordinates.x - coordinates.y, by ring1, ?_⟩
  apply Eq.trans _ readback
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- Every plane point has original signed affine coordinates at a nonzero-area triangle. -/
private theorem affine_coordinates_nonzero (q a b c : Point Fraction.Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0) :
    ∃ x y z : Fraction.Rational, x + y + z = 1 ∧
      Affine.affineCombinationThree x a y b z c = q := by
  let area := positionDeterminant (displacement c a) (displacement c b)
  by_cases positive : 0 < area
  · exact affine_coordinates_positive q a b c positive
  · have nonpositive : area ≤ 0 := Arithmetic.le_of_not_gt_direct positive
    have negative : area < 0 := ⟨nonpositive, fun nonnegative =>
      nonzero (Basic.le_antisymm area 0 nonpositive nonnegative)⟩
    have swapped : positionDeterminant (displacement c b) (displacement c a) = -area := by
      dsimp only [area, displacement, positionDeterminant]
      ring1
    have swappedPositive : 0 < positionDeterminant (displacement c b) (displacement c a) := by
      rw [swapped]
      have negated := Arithmetic.neg_lt_neg_direct negative
      exact (show -(0 : Fraction.Rational) = 0 by ring1) ▸ negated
    obtain ⟨y, x, z, targetSum, reading⟩ := affine_coordinates_positive q b a c swappedPositive
    refine ⟨x, y, z, ?_, ?_⟩
    · exact (show x + y + z = y + x + z by ring1).trans targetSum
    · apply Eq.trans _ reading
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- An inside-to-outside segment exits any nonzero-area triangle through an original bounded edge.

Both orientations use signed coordinates at the same original vertices. The
coordinate stopping construction retains the actual two endpoints and
bounded original edge, including vertices and boundary starting points.
-/
theorem segment_exit_of_nonzero_area (p q a b c : Point Fraction.Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (inside : LiesOnTriangle p a b c) (outside : ¬ LiesOnTriangle q a b c) :
    ∃ s t : Fraction.Rational, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) a t b ∨
       Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) b t c ∨
       Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) c t a) := by
  obtain ⟨u, v, w, hu, hv, hw, sum, pReading⟩ := inside
  obtain ⟨x, y, z, targetSum, qReading⟩ := affine_coordinates_nonzero q a b c nonzero
  exact segment_exit_of_affine_coordinates p q a b c u v w x y z hu hv hw sum pReading
    targetSum qReading outside

/-- An original-edge exit witness rules out triangle membership throughout a strict box.

The supplied exit witness joins the actual two strict box points and one of
three original closed triangle edges, with both parameters in the unit
interval. Edge avoidance is asserted only for those original bounded edges.
-/
theorem outside_of_exit (box : Box) (p q a b c : Point Fraction.Rational)
    (pInside : box.StrictContains (boxPoint p)) (qInside : box.StrictContains (boxPoint q))
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a)))
    (exit : LiesOnTriangle p a b c → ∃ s t : Fraction.Rational,
      0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        (Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) a t b ∨
         Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) b t c ∨
         Affine.affineCombination (1 - s) p s q = Affine.affineCombination (1 - t) c t a)) :
    ¬ LiesOnTriangle p a b c := by
  intro member
  obtain ⟨s, t, hs, hsOne, ht, htOne, edge⟩ := exit member
  have segment := strict_segment box p q pInside qInside s hs hsOne
  rcases edge with ab | bc | ca
  · rw [ab] at segment
    exact avoidAB t ht htOne segment
  · rw [bc] at segment
    exact avoidBC t ht htOne segment
  · rw [ca] at segment
    exact avoidCA t ht htOne segment

/-- An outside query excludes every strict box point from a nonzero-area original triangle.

The three avoidance hypotheses cover the original bounded affine edges,
including endpoints. The query and every classified point lie in the same
strict box; either orientation is admitted.
-/
theorem outside_of_nonzero_area (box : Box) (p q a b c : Point Fraction.Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (pInside : box.StrictContains (boxPoint p)) (qInside : box.StrictContains (boxPoint q))
    (qOutside : ¬ LiesOnTriangle q a b c)
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    ¬ LiesOnTriangle p a b c :=
  outside_of_exit box p q a b c pInside qInside avoidAB avoidBC avoidCA
    (fun member => segment_exit_of_nonzero_area p q a b c nonzero member qOutside)

/-- An outside query classifies every strict box point outside the original triangle.

Only the three original closed affine edges must avoid the strict box. The
zero-area case includes collinear and coincident vertices; in the nonzero case
the segment to the actual outside query gives a bounded original-edge exit.
-/
theorem outside (box : Box) (p q a b c : Point Fraction.Rational)
    (pInside : box.StrictContains (boxPoint p)) (qInside : box.StrictContains (boxPoint q))
    (qOutside : ¬ LiesOnTriangle q a b c)
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    ¬ LiesOnTriangle p a b c := by
  by_cases zero : positionDeterminant (displacement c a) (displacement c b) = 0
  · intro member
    have sideZero : Crossing.side c a b = 0 := by
      have same : Crossing.side c a b = positionDeterminant (displacement c a) (displacement c b) := by
        dsimp only [Crossing.side, displacement, positionDeterminant]
        ring1
      exact same.trans zero
    obtain ⟨t, lower, upper, edge⟩ := LiesOnTriangle.zero_area_edge sideZero member
    rcases edge with ab | bc | ca
    · apply avoidAB t lower upper
      rw [ab]
      exact pInside
    · apply avoidBC t lower upper
      rw [bc]
      exact pInside
    · apply avoidCA t lower upper
      rw [ca]
      exact pInside
  · exact outside_of_nonzero_area box p q a b c zero pInside qInside qOutside avoidAB avoidBC avoidCA

end Purelib.Geometry.Triangles.BoxSeparation
