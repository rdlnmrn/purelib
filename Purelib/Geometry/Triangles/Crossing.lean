module

public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Triangles.Crossing.Side
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Horizontal ray crossings of a rational triangle

Each directed original edge is counted at the positive horizontal ray from
its query point, with the lower endpoint included and the upper endpoint
excluded. The determinant comparison avoids division and includes horizontal
and repeated endpoints without a special construction.
-/

public section

namespace Purelib.Geometry.Triangles.Crossing

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction.Order

/-- The oriented positive horizontal-ray crossing of one original edge.

The lower endpoint is included, the upper endpoint excluded, and the
positive ray is strict: an intersection at the query point contributes zero.
-/
@[expose] def edge (point first last : Point Rational) : Int :=
  if first.y ≤ point.y ∧ point.y < last.y ∧ 0 < side point first last then 1
  else if last.y ≤ point.y ∧ point.y < first.y ∧ side point first last < 0 then -1
  else 0

/-- The signed crossing sum of the three original cyclic triangle edges. -/
@[expose] def triangle (point first second third : Point Rational) : Int :=
  edge point first second + edge point second third + edge point third first

/-- The three original side determinants sum to the signed triangle area. -/
theorem side_sum (point first second third : Point Rational) :
    side point first second + side point second third + side point third first =
      side third first second := by
  dsimp only [side, positionDeterminant, displacement]
  ring1

/-- The three side determinants balance against the original vertical offsets. -/
theorem side_vertical_balance (point first second third : Point Rational) :
    side point first second * (third.y - point.y) +
      side point second third * (first.y - point.y) +
      side point third first * (second.y - point.y) = 0 := by
  dsimp only [side, positionDeterminant, displacement]
  ring1

/-- Two weakly positive crossing-side determinants force the opposite side positive.

The query height lies weakly above the first vertex and strictly below
the other two. At least one of the two displayed side signs is strict;
the conclusion also rules out the lower-endpoint tie in this case.
-/
theorem opposite_side_positive_of_lower (point first second third : Point Rational)
    (lower : first.y ≤ point.y) (secondUpper : point.y < second.y)
    (thirdUpper : point.y < third.y)
    (sides : (0 < side point first second ∧ 0 ≤ side point third first) ∨
      (0 ≤ side point first second ∧ 0 < side point third first)) :
    0 < side point second third := by
  have balance := side_vertical_balance point first second third
  have equation : (point.y - first.y) * side point second third =
      side point first second * (third.y - point.y) +
        side point third first * (second.y - point.y) := by
    calc
      _ = (side point first second * (third.y - point.y) +
          side point third first * (second.y - point.y)) -
        (side point first second * (third.y - point.y) +
          side point second third * (first.y - point.y) +
          side point third first * (second.y - point.y)) := by ring1
      _ = _ := by rw [balance]; ring1
  have thirdDifference := Arithmetic.sub_pos_direct thirdUpper
  have secondDifference := Arithmetic.sub_pos_direct secondUpper
  have rightPositive : 0 < side point first second * (third.y - point.y) +
      side point third first * (second.y - point.y) := by
    rcases sides with ⟨firstStrict, thirdWeak⟩ | ⟨firstWeak, thirdStrict⟩
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.mul_pos_direct firstStrict thirdDifference)
        (Arithmetic.mul_nonneg_direct thirdWeak secondDifference.le)
    · exact Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Arithmetic.mul_nonneg_direct firstWeak thirdDifference.le)
        (Arithmetic.mul_pos_direct thirdStrict secondDifference)
  exact Arithmetic.pos_of_mul_pos_right_direct (equation.symm ▸ rightPositive)
    (Arithmetic.sub_nonneg_direct lower)

/-- Two weakly negative crossing-side determinants force the opposite side negative.

The query height lies weakly above the first vertex and strictly below
the other two. At least one of the two displayed side signs is strict.
-/
theorem opposite_side_negative_of_lower (point first second third : Point Rational)
    (lower : first.y ≤ point.y) (secondUpper : point.y < second.y)
    (thirdUpper : point.y < third.y)
    (sides : (side point first second < 0 ∧ side point third first ≤ 0) ∨
      (side point first second ≤ 0 ∧ side point third first < 0)) :
    side point second third < 0 := by
  have balance := side_vertical_balance point first second third
  have equation : (point.y - first.y) * (-side point second third) =
      (-side point first second) * (third.y - point.y) +
        (-side point third first) * (second.y - point.y) := by
    calc
      _ = ((-side point first second) * (third.y - point.y) +
          (-side point third first) * (second.y - point.y)) +
        (side point first second * (third.y - point.y) +
          side point second third * (first.y - point.y) +
          side point third first * (second.y - point.y)) := by ring1
      _ = _ := by rw [balance]; ring1
  have thirdDifference := Arithmetic.sub_pos_direct thirdUpper
  have secondDifference := Arithmetic.sub_pos_direct secondUpper
  have rightPositive : 0 < (-side point first second) * (third.y - point.y) +
      (-side point third first) * (second.y - point.y) := by
    rcases sides with ⟨firstStrict, thirdWeak⟩ | ⟨firstWeak, thirdStrict⟩
    · have firstPositive : 0 < -side point first second := by
        simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct firstStrict
      have thirdNonnegative : 0 ≤ -side point third first := by
        simpa only [neg_zero] using Arithmetic.neg_le_neg_direct thirdWeak
      exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.mul_pos_direct firstPositive thirdDifference)
        (Arithmetic.mul_nonneg_direct thirdNonnegative secondDifference.le)
    · have firstNonnegative : 0 ≤ -side point first second := by
        simpa only [neg_zero] using Arithmetic.neg_le_neg_direct firstWeak
      have thirdPositive : 0 < -side point third first := by
        simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct thirdStrict
      exact Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Arithmetic.mul_nonneg_direct firstNonnegative thirdDifference.le)
        (Arithmetic.mul_pos_direct thirdPositive secondDifference)
  have oppositePositive : 0 < -side point second third :=
    Arithmetic.pos_of_mul_pos_right_direct (equation.symm ▸ rightPositive)
      (Arithmetic.sub_nonneg_direct lower)
  simpa only [neg_zero, neg_neg] using Arithmetic.neg_lt_neg_direct oppositePositive

/-- At an upper vertex the opposite side balances the two lower-height contributions. -/
theorem side_upper_balance (point first second third : Point Rational) :
    side point second third * (first.y - point.y) =
      side point first second * (point.y - third.y) +
        side point third first * (point.y - second.y) := by
  dsimp only [side, positionDeterminant, displacement]
  ring1

/-- Weak positive side signs at an upper vertex force the opposite side nonnegative.

Both other vertices may have exactly the query height, so the opposite
side is only weakly signed even when one displayed side is strict.
-/
theorem opposite_side_nonnegative_of_upper (point first second third : Point Rational)
    (upper : point.y < first.y) (secondLower : second.y ≤ point.y)
    (thirdLower : third.y ≤ point.y) (firstNonnegative : 0 ≤ side point first second)
    (thirdNonnegative : 0 ≤ side point third first) : 0 ≤ side point second third := by
  have rightNonnegative := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct firstNonnegative (Arithmetic.sub_nonneg_direct thirdLower))
    (Arithmetic.mul_nonneg_direct thirdNonnegative (Arithmetic.sub_nonneg_direct secondLower))
  have product : 0 ≤ side point second third * (first.y - point.y) :=
    (side_upper_balance point first second third).symm ▸ rightNonnegative
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := first.y - point.y) _
    (Arithmetic.sub_pos_direct upper)
  exact (show (0 : Rational) * (first.y - point.y) = 0 by ring1).trans_le product

/-- Weak negative side signs at an upper vertex force the opposite side nonpositive. -/
theorem opposite_side_nonpositive_of_upper (point first second third : Point Rational)
    (upper : point.y < first.y) (secondLower : second.y ≤ point.y)
    (thirdLower : third.y ≤ point.y) (firstNonpositive : side point first second ≤ 0)
    (thirdNonpositive : side point third first ≤ 0) : side point second third ≤ 0 := by
  have firstNonnegative : 0 ≤ -side point first second := by
    simpa only [neg_zero] using Arithmetic.neg_le_neg_direct firstNonpositive
  have thirdNonnegative : 0 ≤ -side point third first := by
    simpa only [neg_zero] using Arithmetic.neg_le_neg_direct thirdNonpositive
  have rightNonnegative := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct firstNonnegative (Arithmetic.sub_nonneg_direct thirdLower))
    (Arithmetic.mul_nonneg_direct thirdNonnegative (Arithmetic.sub_nonneg_direct secondLower))
  have equation : (-side point second third) * (first.y - point.y) =
      (-side point first second) * (point.y - third.y) +
        (-side point third first) * (point.y - second.y) := by
    have original := side_upper_balance point first second third
    calc
      _ = -(side point second third * (first.y - point.y)) := by ring1
      _ = -(side point first second * (point.y - third.y) +
          side point third first * (point.y - second.y)) := congrArg Neg.neg original
      _ = _ := by ring1
  have product : 0 ≤ (-side point second third) * (first.y - point.y) :=
    equation.symm ▸ rightNonnegative
  have nonnegative : 0 ≤ -side point second third := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := first.y - point.y) _
      (Arithmetic.sub_pos_direct upper)
    exact (show (0 : Rational) * (first.y - point.y) = 0 by ring1).trans_le product
  simpa only [neg_zero, neg_neg] using Arithmetic.neg_le_neg_direct nonnegative

/-- Positive orientation and the three actual weak side signs give original barycentric weights.

Each weight is the opposite original side determinant divided by the same
positive signed area. Boundary signs may vanish; the affine reading and
normalization use the original three vertices.
-/
theorem contains_of_positive_sides (point first second third : Point Rational)
    (positive : 0 < side third first second)
    (firstSide : 0 ≤ side point first second)
    (secondSide : 0 ≤ side point second third)
    (thirdSide : 0 ≤ side point third first) :
    LiesOnTriangle point first second third := by
  let area := side third first second
  let a := side point second third / area
  let b := side point third first / area
  let c := side point first second / area
  have sum : a + b + c = 1 := by
    dsimp only [a, b, c]
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (side point first second + side point second third + side point third first) * area⁻¹ := by ring1
      _ = area * area⁻¹ := by rw [side_sum]
      _ = 1 := Fraction.Field.mul_inv_cancel area positive.ne'
  have firstCoordinate : positionDeterminant (displacement third point) (displacement third second) =
      side point second third := by
    dsimp only [positionDeterminant, displacement, side]
    ring1
  have secondCoordinate : positionDeterminant (displacement third first) (displacement third point) =
      side point third first := by
    dsimp only [positionDeterminant, displacement, side]
  have areaOriginal : area = positionDeterminant (displacement third first) (displacement third second) := by
    dsimp only [area, side, positionDeterminant, displacement]
    ring1
  let coordinates := LiesOnTriangle.cornerCoordinates (displacement third first)
    (displacement third second) (displacement third point) area
  have coordinateFirst : coordinates.x = a := by
    dsimp only [coordinates]
    rw [LiesOnTriangle.cornerCoordinates_factory, firstCoordinate]
  have coordinateSecond : coordinates.y = b := by
    dsimp only [coordinates]
    rw [LiesOnTriangle.cornerCoordinates_factory, secondCoordinate]
  have pointOriginal : point = ⟨third.x + 1 * (displacement third point).x,
      third.y + 1 * (displacement third point).y⟩ := by
    apply Point.ext <;> dsimp only [displacement] <;> ring1
  have reading := LiesOnTriangle.corner_ray_readback third first second (displacement third point)
    area positive areaOriginal coordinates rfl 1 point pointOriginal
  have remaining : 1 - 1 * coordinates.x - 1 * coordinates.y = c := by
    rw [coordinateFirst, coordinateSecond]
    calc
      _ = (a + b + c) - a - b := by rw [sum]; ring1
      _ = c := by ring1
  rw [remaining] at reading
  refine LiesOnTriangle.ofWeights point first second third a b c
    (Field.div_nonneg_direct secondSide positive.le)
    (Field.div_nonneg_direct thirdSide positive.le)
    (Field.div_nonneg_direct firstSide positive.le) sum ?_
  apply Eq.trans _ reading
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;>
    rw [coordinateFirst, coordinateSecond] <;> ring1

/-- Negative orientation and the three actual weak side signs give original barycentric weights.

Reversing the first two vertices makes the signed area positive; the
resulting weights are then returned to the original vertex order.
-/
theorem contains_of_negative_sides (point first second third : Point Rational)
    (negative : side third first second < 0)
    (firstSide : side point first second ≤ 0)
    (secondSide : side point second third ≤ 0)
    (thirdSide : side point third first ≤ 0) :
    LiesOnTriangle point first second third := by
  have positive : 0 < side third second first := by
    rw [side_reverse]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct negative
  have firstPositive : 0 ≤ side point second first := by
    rw [side_reverse]
    simpa only [neg_zero] using Arithmetic.neg_le_neg_direct firstSide
  have secondPositive : 0 ≤ side point first third := by
    rw [side_reverse]
    simpa only [neg_zero] using Arithmetic.neg_le_neg_direct thirdSide
  have thirdPositive : 0 ≤ side point third second := by
    rw [side_reverse]
    simpa only [neg_zero] using Arithmetic.neg_le_neg_direct secondSide
  obtain ⟨a, b, c, aNonnegative, bNonnegative, cNonnegative, sum, reading⟩ :=
    contains_of_positive_sides point second first third positive firstPositive secondPositive thirdPositive
  refine LiesOnTriangle.ofWeights point first second third b a c
    bNonnegative aNonnegative cNonnegative ?_ ?_
  · calc
      _ = a + b + c := by ring1
      _ = 1 := sum
  · apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- An edge whose endpoints have the same height cannot cross the ray. -/
theorem edge_of_horizontal (point first last : Point Rational) (horizontal : first.y = last.y) :
    edge point first last = 0 := by
  unfold edge
  have noUp : ¬ (first.y ≤ point.y ∧ point.y < last.y ∧ 0 < side point first last) := by
    intro h
    exact h.2.1.2 (horizontal ▸ h.1)
  have noDown : ¬ (last.y ≤ point.y ∧ point.y < first.y ∧ side point first last < 0) := by
    intro h
    exact h.2.1.2 (horizontal.symm ▸ h.1)
  rw [ite_eq_right noUp, ite_eq_right noDown]

/-- An edge through the query point's supporting line has zero strict-ray crossing. -/
theorem edge_of_side_zero (point first last : Point Rational) (collinear : side point first last = 0) :
    edge point first last = 0 := by
  unfold edge
  rw [collinear]
  have noUp : ¬ (first.y ≤ point.y ∧ point.y < last.y ∧ (0 : Rational) < 0) := by
    intro h
    exact h.2.2.2 (Basic.le_refl 0)
  have noDown : ¬ (last.y ≤ point.y ∧ point.y < first.y ∧ (0 : Rational) < 0) := by
    intro h
    exact h.2.2.2 (Basic.le_refl 0)
  rw [ite_eq_right noUp, ite_eq_right noDown]

/-- An ascending edge reads its crossing from its actual strict side sign. -/
theorem edge_of_ascending (point first last : Point Rational)
    (lower : first.y ≤ point.y) (upper : point.y < last.y) :
    edge point first last = if 0 < side point first last then 1 else 0 := by
  unfold edge
  by_cases positive : 0 < side point first last
  · rw [ite_eq_left ⟨lower, upper, positive⟩, ite_eq_left positive]
  · rw [ite_eq_right (fun h => positive h.2.2),
      ite_eq_right (fun h => h.2.1.2 lower), ite_eq_right positive]

/-- A descending edge reads its crossing from its actual strict negative side sign. -/
theorem edge_of_descending (point first last : Point Rational)
    (upper : point.y < first.y) (lower : last.y ≤ point.y) :
    edge point first last = if side point first last < 0 then -1 else 0 := by
  unfold edge
  rw [ite_eq_right (fun h => h.2.1.2 lower)]
  by_cases negative : side point first last < 0
  · rw [ite_eq_left ⟨lower, upper, negative⟩, ite_eq_left negative]
  · rw [ite_eq_right (fun h => negative h.2.2), ite_eq_right negative]

/-- An edge with both endpoints above the ray has zero crossing. -/
theorem edge_of_above (point first last : Point Rational)
    (firstAbove : point.y < first.y) (lastAbove : point.y < last.y) :
    edge point first last = 0 := by
  unfold edge
  rw [ite_eq_right (fun h => firstAbove.2 h.1), ite_eq_right (fun h => lastAbove.2 h.1)]

/-- An edge with both endpoints at or below the ray has zero crossing. -/
theorem edge_of_below (point first last : Point Rational)
    (firstBelow : first.y ≤ point.y) (lastBelow : last.y ≤ point.y) :
    edge point first last = 0 := by
  unfold edge
  rw [ite_eq_right (fun h => h.2.1.2 lastBelow), ite_eq_right (fun h => h.2.1.2 firstBelow)]

/-- A nonzero crossing with one upper vertex selects opposite signed side cases. -/
theorem sides_of_crossing_one_upper (point first second third : Point Rational)
    (upper : point.y < first.y) (secondLower : second.y ≤ point.y)
    (thirdLower : third.y ≤ point.y) (nonzero : triangle point first second third ≠ 0) :
    (side point first second < 0 ∧ side point third first ≤ 0) ∨
      (0 ≤ side point first second ∧ 0 < side point third first) := by
  unfold triangle at nonzero
  rw [edge_of_descending _ _ _ upper secondLower, edge_of_below _ _ _ secondLower thirdLower,
    edge_of_ascending _ _ _ thirdLower upper] at nonzero
  by_cases firstNegative : side point first second < 0
  · by_cases thirdPositive : 0 < side point third first
    · rw [ite_eq_left firstNegative, ite_eq_left thirdPositive] at nonzero
      exact (nonzero (by decide)).elim
    · exact .inl ⟨firstNegative, Arithmetic.le_of_not_gt_direct thirdPositive⟩
  · by_cases thirdPositive : 0 < side point third first
    · exact .inr ⟨Arithmetic.le_of_not_gt_direct firstNegative, thirdPositive⟩
    · rw [ite_eq_right firstNegative, ite_eq_right thirdPositive] at nonzero
      exact (nonzero (by decide)).elim

/-- A nonzero original crossing contains the point when exactly the first vertex is upper.

The two lower vertices may lie on the query height, including horizontal
edges and endpoint ties. The original side determinants give the witness.
-/
theorem contains_of_crossing_one_upper (point first second third : Point Rational)
    (upper : point.y < first.y) (secondLower : second.y ≤ point.y)
    (thirdLower : third.y ≤ point.y) (nonzero : triangle point first second third ≠ 0) :
    LiesOnTriangle point first second third := by
  rcases sides_of_crossing_one_upper point first second third upper secondLower thirdLower nonzero with
    ⟨firstNegative, thirdNonpositive⟩ | ⟨firstNonnegative, thirdPositive⟩
  · have secondNonpositive := opposite_side_nonpositive_of_upper point first second third upper
      secondLower thirdLower firstNegative.le thirdNonpositive
    have firstPositive : 0 < -side point first second := by
      simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct firstNegative
    have secondNonnegative : 0 ≤ -side point second third := by
      simpa only [neg_zero] using Arithmetic.neg_le_neg_direct secondNonpositive
    have thirdNonnegative : 0 ≤ -side point third first := by
      simpa only [neg_zero] using Arithmetic.neg_le_neg_direct thirdNonpositive
    have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct firstPositive secondNonnegative) thirdNonnegative
    have negArea : -side point first second + -side point second third + -side point third first =
        -side third first second := by
      calc
        _ = -(side point first second + side point second third + side point third first) := by ring1
        _ = _ := congrArg Neg.neg (side_sum point first second third)
    have areaNegative : side third first second < 0 := by
      have positive : 0 < -side third first second := sumPositive.trans_eq negArea
      simpa only [neg_zero, neg_neg] using Arithmetic.neg_lt_neg_direct positive
    exact contains_of_negative_sides point first second third areaNegative
      firstNegative.le secondNonpositive thirdNonpositive
  · have secondNonnegative := opposite_side_nonnegative_of_upper point first second third upper
      secondLower thirdLower firstNonnegative thirdPositive.le
    have sumPositive := Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.add_le_add_direct firstNonnegative secondNonnegative) thirdPositive
    have areaPositive : 0 < side third first second :=
      sumPositive.trans_eq (side_sum point first second third)
    exact contains_of_positive_sides point first second third areaPositive
      firstNonnegative secondNonnegative thirdPositive.le

/-- A nonzero crossing with one lower vertex selects opposite signed side cases.

The two rising and falling edges are compared using the actual half-open
height conditions. The all-crossing and no-crossing cases cancel exactly.
-/
theorem sides_of_crossing_one_lower (point first second third : Point Rational)
    (lower : first.y ≤ point.y) (secondUpper : point.y < second.y)
    (thirdUpper : point.y < third.y) (nonzero : triangle point first second third ≠ 0) :
    (0 < side point first second ∧ 0 ≤ side point third first) ∨
      (side point first second ≤ 0 ∧ side point third first < 0) := by
  unfold triangle at nonzero
  rw [edge_of_ascending _ _ _ lower secondUpper, edge_of_above _ _ _ secondUpper thirdUpper,
    edge_of_descending _ _ _ thirdUpper lower] at nonzero
  by_cases firstPositive : 0 < side point first second
  · by_cases thirdNegative : side point third first < 0
    · rw [ite_eq_left firstPositive, ite_eq_left thirdNegative] at nonzero
      exact (nonzero (by decide)).elim
    · exact .inl ⟨firstPositive, Arithmetic.le_of_not_gt_direct thirdNegative⟩
  · by_cases thirdNegative : side point third first < 0
    · exact .inr ⟨Arithmetic.le_of_not_gt_direct firstPositive, thirdNegative⟩
    · rw [ite_eq_right firstPositive, ite_eq_right thirdNegative] at nonzero
      exact (nonzero (by decide)).elim

/-- A nonzero original crossing contains the point when exactly the first vertex is lower.

The half-open edge cases determine two signs. Vertical balance forces
the third sign and a nonzero oriented area, after which the original
determinant quotients give the normalized barycentric witness.
-/
theorem contains_of_crossing_one_lower (point first second third : Point Rational)
    (lower : first.y ≤ point.y) (secondUpper : point.y < second.y)
    (thirdUpper : point.y < third.y) (nonzero : triangle point first second third ≠ 0) :
    LiesOnTriangle point first second third := by
  rcases sides_of_crossing_one_lower point first second third lower secondUpper thirdUpper nonzero with
    ⟨firstPositive, thirdNonnegative⟩ | ⟨firstNonpositive, thirdNegative⟩
  · have secondPositive := opposite_side_positive_of_lower point first second third lower
      secondUpper thirdUpper (.inl ⟨firstPositive, thirdNonnegative⟩)
    have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct firstPositive secondPositive.le) thirdNonnegative
    have areaPositive : 0 < side third first second :=
      sumPositive.trans_eq (side_sum point first second third)
    exact contains_of_positive_sides point first second third areaPositive
      firstPositive.le secondPositive.le thirdNonnegative
  · have secondNegative := opposite_side_negative_of_lower point first second third lower
      secondUpper thirdUpper (.inr ⟨firstNonpositive, thirdNegative⟩)
    have firstNonnegative : 0 ≤ -side point first second := by
      simpa only [neg_zero] using Arithmetic.neg_le_neg_direct firstNonpositive
    have secondPositive : 0 < -side point second third := by
      simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct secondNegative
    have thirdPositive : 0 < -side point third first := by
      simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct thirdNegative
    have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_nonneg_of_pos_direct firstNonnegative secondPositive) thirdPositive.le
    have negArea : -side point first second + -side point second third + -side point third first =
        -side third first second := by
      calc
        _ = -(side point first second + side point second third + side point third first) := by ring1
        _ = _ := congrArg Neg.neg (side_sum point first second third)
    have areaNegative : side third first second < 0 := by
      have positive : 0 < -side third first second := sumPositive.trans_eq negArea
      simpa only [neg_zero, neg_neg] using Arithmetic.neg_lt_neg_direct positive
    exact contains_of_negative_sides point first second third areaNegative
      firstNonpositive secondNegative.le thirdNegative.le

/-- Three zero side determinants make the original strict-ray crossing sum vanish. -/
theorem triangle_of_sides_zero (point first second third : Point Rational)
    (firstZero : side point first second = 0) (secondZero : side point second third = 0)
    (thirdZero : side point third first = 0) : triangle point first second third = 0 := by
  unfold triangle
  rw [edge_of_side_zero _ _ _ firstZero, edge_of_side_zero _ _ _ secondZero,
    edge_of_side_zero _ _ _ thirdZero]
  rfl

/-- Cyclic rotation preserves the three original signed edge crossings. -/
theorem triangle_rotate (point first second third : Point Rational) :
    triangle point first second third = triangle point second third first := by
  unfold triangle
  ring1

/-- A nonzero original crossing remains nonzero after cyclic rotation. -/
theorem triangle_rotate_nonzero (point first second third : Point Rational)
    (nonzero : triangle point first second third ≠ 0) : triangle point second third first ≠ 0 := by
  intro zero
  exact nonzero ((triangle_rotate point first second third).trans zero)

/-- Three vertices above the query height have zero original crossing. -/
theorem triangle_of_above (point first second third : Point Rational)
    (firstAbove : point.y < first.y) (secondAbove : point.y < second.y)
    (thirdAbove : point.y < third.y) : triangle point first second third = 0 := by
  unfold triangle
  rw [edge_of_above _ _ _ firstAbove secondAbove, edge_of_above _ _ _ secondAbove thirdAbove,
    edge_of_above _ _ _ thirdAbove firstAbove]
  rfl

/-- Three vertices at or below the query height have zero original crossing. -/
theorem triangle_of_below (point first second third : Point Rational)
    (firstBelow : first.y ≤ point.y) (secondBelow : second.y ≤ point.y)
    (thirdBelow : third.y ≤ point.y) : triangle point first second third = 0 := by
  unfold triangle
  rw [edge_of_below _ _ _ firstBelow secondBelow, edge_of_below _ _ _ secondBelow thirdBelow,
    edge_of_below _ _ _ thirdBelow firstBelow]
  rfl

/-- Strictly positive original sides exclude three vertices above the query height. -/
private theorem not_all_above_of_positive (point first second third : Point Rational)
    (h₁ : 0 < side point first second) (h₂ : 0 < side point second third)
    (h₃ : 0 < side point third first) (a : point.y < first.y)
    (b : point.y < second.y) (c : point.y < third.y) : False := by
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct h₁ (Arithmetic.sub_pos_direct c))
      (Arithmetic.mul_pos_direct h₂ (Arithmetic.sub_pos_direct a)).le)
    (Arithmetic.mul_pos_direct h₃ (Arithmetic.sub_pos_direct b)).le
  exact (positive.trans_eq (side_vertical_balance point first second third)).2 (Basic.le_refl 0)

/-- Positive sides exclude three lower vertices when the first is strictly lower. -/
private theorem not_all_below_strict_of_positive (point first second third : Point Rational)
    (h₁ : 0 < side point first second) (h₂ : 0 < side point second third)
    (h₃ : 0 < side point third first) (a : first.y < point.y)
    (b : second.y ≤ point.y) (c : third.y ≤ point.y) : False := by
  have positive := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct h₁.le (Arithmetic.sub_nonneg_direct c))
      (Arithmetic.mul_nonneg_direct h₃.le (Arithmetic.sub_nonneg_direct b)))
    (Arithmetic.mul_pos_direct h₂ (Arithmetic.sub_pos_direct a))
  have balance : side point first second * (point.y - third.y) +
      side point third first * (point.y - second.y) +
      side point second third * (point.y - first.y) = 0 := by
    have original := side_vertical_balance point first second third
    calc
      _ = -(side point first second * (third.y - point.y) +
          side point second third * (first.y - point.y) +
          side point third first * (second.y - point.y)) := by ring1
      _ = 0 := by rw [original]; ring1
  exact (positive.trans_eq balance).2 (Basic.le_refl 0)

/-- Strictly positive original sides exclude three vertices at or below the query height. -/
private theorem not_all_below_of_positive (point first second third : Point Rational)
    (h₁ : 0 < side point first second) (h₂ : 0 < side point second third)
    (h₃ : 0 < side point third first) (a : first.y ≤ point.y)
    (b : second.y ≤ point.y) (c : third.y ≤ point.y) : False := by
  by_cases firstStrict : first.y < point.y
  · exact not_all_below_strict_of_positive point first second third h₁ h₂ h₃ firstStrict b c
  · by_cases secondStrict : second.y < point.y
    · exact not_all_below_strict_of_positive point second third first h₂ h₃ h₁ secondStrict c a
    · have firstEq : first.y = point.y := Basic.le_antisymm _ _ a
        (Arithmetic.le_of_not_gt_direct firstStrict)
      have secondEq : second.y = point.y := Basic.le_antisymm _ _ b
        (Arithmetic.le_of_not_gt_direct secondStrict)
      have zero : side point first second = 0 := by
        dsimp only [side, positionDeterminant, displacement]
        rw [firstEq, secondEq]
        ring1
      exact (h₁.trans_eq zero).2 (Basic.le_refl 0)

/-- Three strictly positive original side determinants give one positive ray crossing.

The actual cyclic edges use the lower-inclusive, upper-exclusive height rule;
query-height vertex ties are included in the same proof.
-/
theorem triangle_of_positive_sides (point first second third : Point Rational)
    (h₁ : 0 < side point first second) (h₂ : 0 < side point second third)
    (h₃ : 0 < side point third first) : triangle point first second third = 1 := by
  have oneLower (a b c : Point Rational) (ha : a.y ≤ point.y)
      (hb : point.y < b.y) (hc : point.y < c.y)
      (ab : 0 < side point a b) (ca : 0 < side point c a) :
      triangle point a b c = 1 := by
    unfold triangle
    rw [edge_of_ascending _ _ _ ha hb, edge_of_above _ _ _ hb hc,
      edge_of_descending _ _ _ hc ha, ite_eq_left ab, ite_eq_right (fun negative => ca.2 negative.le)]
    rfl
  have oneUpper (a b c : Point Rational) (ha : point.y < a.y)
      (hb : b.y ≤ point.y) (hc : c.y ≤ point.y)
      (ab : 0 < side point a b) (ca : 0 < side point c a) :
      triangle point a b c = 1 := by
    unfold triangle
    rw [edge_of_descending _ _ _ ha hb, edge_of_below _ _ _ hb hc,
      edge_of_ascending _ _ _ hc ha, ite_eq_right (fun negative => ab.2 negative.le), ite_eq_left ca]
    rfl
  by_cases a : first.y ≤ point.y
  · by_cases b : second.y ≤ point.y
    · by_cases c : third.y ≤ point.y
      · exact (not_all_below_of_positive point first second third h₁ h₂ h₃ a b c).elim
      · exact (triangle_rotate point first second third).trans
          ((triangle_rotate point second third first).trans
            (oneUpper third first second (Arithmetic.lt_of_not_ge_direct c) a b h₃ h₂))
    · by_cases c : third.y ≤ point.y
      · exact (triangle_rotate point first second third).trans
          (oneUpper second third first (Arithmetic.lt_of_not_ge_direct b) c a h₂ h₁)
      · exact oneLower first second third a (Arithmetic.lt_of_not_ge_direct b)
          (Arithmetic.lt_of_not_ge_direct c) h₁ h₃
  · by_cases b : second.y ≤ point.y
    · by_cases c : third.y ≤ point.y
      · exact oneUpper first second third (Arithmetic.lt_of_not_ge_direct a) b c h₁ h₃
      · exact (triangle_rotate point first second third).trans
          (oneLower second third first b (Arithmetic.lt_of_not_ge_direct c)
            (Arithmetic.lt_of_not_ge_direct a) h₂ h₁)
    · by_cases c : third.y ≤ point.y
      · exact (triangle_rotate point first second third).trans
          ((triangle_rotate point second third first).trans
            (oneLower third first second c (Arithmetic.lt_of_not_ge_direct a)
              (Arithmetic.lt_of_not_ge_direct b) h₃ h₂))
      · exact (not_all_above_of_positive point first second third h₁ h₂ h₃
          (Arithmetic.lt_of_not_ge_direct a) (Arithmetic.lt_of_not_ge_direct b)
          (Arithmetic.lt_of_not_ge_direct c)).elim

/-- Reversing an original edge negates its half-open crossing. -/
theorem edge_reverse (point first last : Point Rational) :
    edge point last first = -edge point first last := by
  by_cases firstBelow : first.y ≤ point.y
  · by_cases lastBelow : last.y ≤ point.y
    · rw [edge_of_below _ _ _ lastBelow firstBelow, edge_of_below _ _ _ firstBelow lastBelow]
      rfl
    · have lastAbove := Arithmetic.lt_of_not_ge_direct lastBelow
      rw [edge_of_descending _ _ _ lastAbove firstBelow,
        edge_of_ascending _ _ _ firstBelow lastAbove, side_reverse]
      by_cases positive : 0 < side point first last
      · have negative : -side point first last < 0 := by
          simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct positive
        rw [ite_eq_left positive, ite_eq_left negative]
      · have nonnegative : ¬ -side point first last < 0 := by
          intro negative
          have : 0 < side point first last := by
            simpa only [neg_zero, neg_neg] using Arithmetic.neg_lt_neg_direct negative
          exact positive this
        rw [ite_eq_right positive, ite_eq_right nonnegative]
        rfl
  · have firstAbove := Arithmetic.lt_of_not_ge_direct firstBelow
    by_cases lastBelow : last.y ≤ point.y
    · rw [edge_of_ascending _ _ _ lastBelow firstAbove,
        edge_of_descending _ _ _ firstAbove lastBelow, side_reverse]
      by_cases negative : side point first last < 0
      · have positive : 0 < -side point first last := by
          simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct negative
        rw [ite_eq_left negative, ite_eq_left positive]
        rfl
      · have nonpositive : ¬ 0 < -side point first last := by
          intro positive
          have : side point first last < 0 := by
            simpa only [neg_zero, neg_neg] using Arithmetic.neg_lt_neg_direct positive
          exact negative this
        rw [ite_eq_right negative, ite_eq_right nonpositive]
        rfl
    · have lastAbove := Arithmetic.lt_of_not_ge_direct lastBelow
      rw [edge_of_above _ _ _ lastAbove firstAbove, edge_of_above _ _ _ firstAbove lastAbove]
      rfl

/-- Splitting an edge retains the signed crossing of the original triangle.

No collinearity or distinctness is assumed, including at the query height.
-/
theorem edge_subdivision (point first middle last : Point Rational) :
    edge point first middle + edge point middle last =
      edge point first last + triangle point first middle last := by
  unfold triangle
  rw [edge_reverse point first last]
  ring1

/-- The ordered crossings along a chain through the supplied intermediate vertices.

The final edge to `last` is retained even when the intermediate list is empty.
-/
@[expose] def chainEdges (point first : Point Rational) :
    List (Point Rational) → Point Rational → List Int
  | [], last => [edge point first last]
  | middle :: rest, last => edge point first middle :: chainEdges point middle rest last

/-- The ordered triangle residuals for the original intermediate occurrences.

Each triangle uses the current vertex, the next intermediate vertex, and the
unchanged final endpoint. Repeated vertices and nonzero residuals are retained.
-/
@[expose] def chainResiduals (point first : Point Rational) :
    List (Point Rational) → Point Rational → List Int
  | [], _ => []
  | middle :: rest, last =>
      triangle point first middle last :: chainResiduals point middle rest last

section

-- Retain the direct integer zero in the finite sums.
local instance : Zero Int := ⟨0⟩

/-- The chain crossing is the original edge crossing plus all ordered residuals. -/
theorem chainEdges_sum (point first : Point Rational)
    (middle : List (Point Rational)) (last : Point Rational) :
    (chainEdges point first middle last).sum =
      edge point first last + (chainResiduals point first middle last).sum := by
  induction middle generalizing first with
  | nil => rfl
  | cons next rest ih =>
    change edge point first next + (chainEdges point next rest last).sum =
      edge point first last +
        (triangle point first next last + (chainResiduals point next rest last).sum)
    rw [ih]
    calc
      _ = (edge point first next + edge point next last) +
          (chainResiduals point next rest last).sum := by ring1
      _ = (edge point first last + triangle point first next last) +
          (chainResiduals point next rest last).sum :=
        congrArg (fun n => n + (chainResiduals point next rest last).sum)
          (edge_subdivision point first next last)
      _ = _ := by ring1

end

/-- Appending consecutive subchains preserves each directed edge occurrence. -/
theorem chainEdges_append (point first : Point Rational)
    (before : List (Point Rational)) (join : Point Rational)
    (after : List (Point Rational)) (last : Point Rational) :
    chainEdges point first (before ++ join :: after) last =
      chainEdges point first before join ++ chainEdges point join after last := by
  induction before generalizing first with
  | nil => rfl
  | cons next rest ih =>
    change edge point first next :: chainEdges point next (rest ++ join :: after) last =
      edge point first next :: (chainEdges point next rest join ++ chainEdges point join after last)
    rw [ih]

/-- Reversing the intermediate occurrences reverses and negates every original edge.

The result is an ordered list equality, including repeated and collapsed edges.
-/
theorem chainEdges_reverse (point first : Point Rational)
    (middle : List (Point Rational)) (last : Point Rational) :
    chainEdges point last middle.reverse first =
      ((chainEdges point first middle last).reverse.map fun value => -value) := by
  induction middle generalizing first with
  | nil =>
    change [edge point last first] = [-edge point first last]
    rw [edge_reverse]
  | cons next rest ih =>
    change chainEdges point last (next :: rest).reverse first =
      ((edge point first next :: chainEdges point next rest last).reverse.map fun value => -value)
    rw [Purelib.Data.List.Reverse.reverse_cons, chainEdges_append,
      ih, Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Map.map_append]
    change _ ++ [edge point next first] = _ ++ [-edge point first next]
    rw [edge_reverse]

/-- Reversing the last two original vertices negates the signed ray crossing. -/
theorem triangle_reverse (point first second third : Point Rational) :
    triangle point first third second = -triangle point first second third := by
  unfold triangle
  rw [edge_reverse point first third, edge_reverse point third second,
    edge_reverse point second first]
  ring1

/-- Three strictly negative original side determinants give one negative ray crossing.

Reversal uses the same original point and edges and preserves all half-open
ties; no boundary equivalence is asserted.
-/
theorem triangle_of_negative_sides (point first second third : Point Rational)
    (h₁ : side point first second < 0) (h₂ : side point second third < 0)
    (h₃ : side point third first < 0) : triangle point first second third = -1 := by
  have ab : 0 < side point first third := by
    rw [side_reverse]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct h₃
  have bc : 0 < side point third second := by
    rw [side_reverse]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct h₂
  have ca : 0 < side point second first := by
    rw [side_reverse]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct h₁
  have crossing := triangle_of_positive_sides point first third second ab bc ca
  rw [triangle_reverse] at crossing
  have result := congrArg Neg.neg crossing
  simpa only [neg_neg] using result

/-- A nonzero original horizontal-ray crossing gives original barycentric containment.

The actual three signed edge crossings determine the vertex-height case.
The proof constructs nonnegative normalized weights from the original signed
determinants, including horizontal edges, endpoint ties and degenerate input;
no orientation or nonzero-area assumption is supplied by the caller.
-/
theorem contains_of_crossing (point first second third : Point Rational)
    (nonzero : triangle point first second third ≠ 0) : LiesOnTriangle point first second third := by
  have rotated := triangle_rotate_nonzero point first second third nonzero
  have rotatedTwice := triangle_rotate_nonzero point second third first rotated
  by_cases firstBelow : first.y ≤ point.y
  · by_cases secondBelow : second.y ≤ point.y
    · by_cases thirdBelow : third.y ≤ point.y
      · exact (nonzero (triangle_of_below point first second third firstBelow secondBelow thirdBelow)).elim
      · have thirdAbove : point.y < third.y := Arithmetic.lt_of_not_ge_direct thirdBelow
        exact (contains_of_crossing_one_upper point third first second thirdAbove firstBelow secondBelow
          rotatedTwice).rotate
    · have secondAbove : point.y < second.y := Arithmetic.lt_of_not_ge_direct secondBelow
      by_cases thirdBelow : third.y ≤ point.y
      · exact ((contains_of_crossing_one_upper point second third first secondAbove thirdBelow firstBelow
          rotated).rotate).rotate
      · have thirdAbove : point.y < third.y := Arithmetic.lt_of_not_ge_direct thirdBelow
        exact contains_of_crossing_one_lower point first second third firstBelow secondAbove thirdAbove nonzero
  · have firstAbove : point.y < first.y := Arithmetic.lt_of_not_ge_direct firstBelow
    by_cases secondBelow : second.y ≤ point.y
    · by_cases thirdBelow : third.y ≤ point.y
      · exact contains_of_crossing_one_upper point first second third firstAbove secondBelow thirdBelow nonzero
      · have thirdAbove : point.y < third.y := Arithmetic.lt_of_not_ge_direct thirdBelow
        exact ((contains_of_crossing_one_lower point second third first secondBelow thirdAbove firstAbove
          rotated).rotate).rotate
    · have secondAbove : point.y < second.y := Arithmetic.lt_of_not_ge_direct secondBelow
      by_cases thirdBelow : third.y ≤ point.y
      · exact (contains_of_crossing_one_lower point third first second thirdBelow firstAbove secondAbove
          rotatedTwice).rotate
      · have thirdAbove : point.y < third.y := Arithmetic.lt_of_not_ge_direct thirdBelow
        exact (nonzero (triangle_of_above point first second third firstAbove secondAbove thirdAbove)).elim

/-- A nonzero crossing with one upper vertex and nonzero side determinants has uniform strict signs. -/
private theorem strict_sides_of_crossing_one_upper (point first second third : Point Rational)
    (upper : point.y < first.y) (secondLower : second.y ≤ point.y)
    (thirdLower : third.y ≤ point.y) (nonzero : triangle point first second third ≠ 0)
    (firstNonzero : side point first second ≠ 0) (secondNonzero : side point second third ≠ 0)
    (thirdNonzero : side point third first ≠ 0) :
    (0 < side point first second ∧ 0 < side point second third ∧ 0 < side point third first) ∨
      (side point first second < 0 ∧ side point second third < 0 ∧ side point third first < 0) := by
  rcases sides_of_crossing_one_upper point first second third upper secondLower thirdLower nonzero with
    ⟨firstNegative, thirdNonpositive⟩ | ⟨firstNonnegative, thirdPositive⟩
  · have secondNonpositive := opposite_side_nonpositive_of_upper point first second third upper
      secondLower thirdLower firstNegative.le thirdNonpositive
    exact .inr ⟨firstNegative, lt_of_le_of_ne secondNonpositive secondNonzero,
      lt_of_le_of_ne thirdNonpositive thirdNonzero⟩
  · have secondNonnegative := opposite_side_nonnegative_of_upper point first second third upper
      secondLower thirdLower firstNonnegative thirdPositive.le
    exact .inl ⟨lt_of_le_of_ne firstNonnegative (Ne.symm firstNonzero),
      lt_of_le_of_ne secondNonnegative (Ne.symm secondNonzero), thirdPositive⟩

/-- A nonzero crossing with one lower vertex and nonzero side determinants has uniform strict signs. -/
private theorem strict_sides_of_crossing_one_lower (point first second third : Point Rational)
    (lower : first.y ≤ point.y) (secondUpper : point.y < second.y)
    (thirdUpper : point.y < third.y) (nonzero : triangle point first second third ≠ 0)
    (firstNonzero : side point first second ≠ 0) (thirdNonzero : side point third first ≠ 0) :
    (0 < side point first second ∧ 0 < side point second third ∧ 0 < side point third first) ∨
      (side point first second < 0 ∧ side point second third < 0 ∧ side point third first < 0) := by
  rcases sides_of_crossing_one_lower point first second third lower secondUpper thirdUpper nonzero with
    ⟨firstPositive, thirdNonnegative⟩ | ⟨firstNonpositive, thirdNegative⟩
  · exact .inl ⟨firstPositive,
      opposite_side_positive_of_lower point first second third lower secondUpper thirdUpper
        (.inl ⟨firstPositive, thirdNonnegative⟩),
      lt_of_le_of_ne thirdNonnegative (Ne.symm thirdNonzero)⟩
  · exact .inr ⟨lt_of_le_of_ne firstNonpositive firstNonzero,
      opposite_side_negative_of_lower point first second third lower secondUpper thirdUpper
        (.inr ⟨firstNonpositive, thirdNegative⟩), thirdNegative⟩

/-- A nonzero triangle crossing away from all three supporting lines has uniform strict side signs.

The determinants and crossing use the original cyclic vertices. The height
cases include ties and degenerate triangles; the hypotheses exclude each
whole supporting line, which is stronger than avoiding the finite edges.
The closed-edge version below derives those determinant hypotheses from
the original crossing and avoidance of the three finite edges.
-/
theorem strict_sides_of_crossing (point first second third : Point Rational)
    (nonzero : triangle point first second third ≠ 0)
    (firstNonzero : side point first second ≠ 0) (secondNonzero : side point second third ≠ 0)
    (thirdNonzero : side point third first ≠ 0) :
    (0 < side point first second ∧ 0 < side point second third ∧ 0 < side point third first) ∨
      (side point first second < 0 ∧ side point second third < 0 ∧ side point third first < 0) := by
  have rotated := triangle_rotate_nonzero point first second third nonzero
  have rotatedTwice := triangle_rotate_nonzero point second third first rotated
  by_cases firstBelow : first.y ≤ point.y
  · by_cases secondBelow : second.y ≤ point.y
    · by_cases thirdBelow : third.y ≤ point.y
      · exact (nonzero (triangle_of_below point first second third firstBelow secondBelow thirdBelow)).elim
      · have thirdAbove := Arithmetic.lt_of_not_ge_direct thirdBelow
        rcases strict_sides_of_crossing_one_upper point third first second thirdAbove firstBelow secondBelow
            rotatedTwice thirdNonzero firstNonzero secondNonzero with h | h
        · exact .inl ⟨h.2.1, h.2.2, h.1⟩
        · exact .inr ⟨h.2.1, h.2.2, h.1⟩
    · have secondAbove := Arithmetic.lt_of_not_ge_direct secondBelow
      by_cases thirdBelow : third.y ≤ point.y
      · rcases strict_sides_of_crossing_one_upper point second third first secondAbove thirdBelow firstBelow
            rotated secondNonzero thirdNonzero firstNonzero with h | h
        · exact .inl ⟨h.2.2, h.1, h.2.1⟩
        · exact .inr ⟨h.2.2, h.1, h.2.1⟩
      · have thirdAbove := Arithmetic.lt_of_not_ge_direct thirdBelow
        exact strict_sides_of_crossing_one_lower point first second third firstBelow secondAbove thirdAbove
          nonzero firstNonzero thirdNonzero
  · have firstAbove := Arithmetic.lt_of_not_ge_direct firstBelow
    by_cases secondBelow : second.y ≤ point.y
    · by_cases thirdBelow : third.y ≤ point.y
      · exact strict_sides_of_crossing_one_upper point first second third firstAbove secondBelow thirdBelow
          nonzero firstNonzero secondNonzero thirdNonzero
      · have thirdAbove := Arithmetic.lt_of_not_ge_direct thirdBelow
        rcases strict_sides_of_crossing_one_lower point second third first secondBelow thirdAbove firstAbove
            rotated secondNonzero firstNonzero with h | h
        · exact .inl ⟨h.2.2, h.1, h.2.1⟩
        · exact .inr ⟨h.2.2, h.1, h.2.1⟩
    · have secondAbove := Arithmetic.lt_of_not_ge_direct secondBelow
      by_cases thirdBelow : third.y ≤ point.y
      · rcases strict_sides_of_crossing_one_lower point third first second thirdBelow firstAbove secondAbove
            rotatedTwice thirdNonzero secondNonzero with h | h
        · exact .inl ⟨h.2.1, h.2.2, h.1⟩
        · exact .inr ⟨h.2.1, h.2.2, h.1⟩
      · have thirdAbove := Arithmetic.lt_of_not_ge_direct thirdBelow
        exact (nonzero (triangle_of_above point first second third firstAbove secondAbove thirdAbove)).elim

/-- The original side determinant is the opposite barycentric weight times the signed area. -/
private theorem side_of_weights (point first second third : Point Rational)
    (a b c : Rational) (sum : a + b + c = 1)
    (reading : Affine.affineCombinationThree a first b second c third = point) :
    side point first second = c * side third first second := by
  have aEq : a = 1 - b - c := by
    calc
      a = (a + b + c) - b - c := by ring1
      _ = 1 - b - c := by rw [sum]
  rw [← reading, aEq]
  dsimp only [side, positionDeterminant, displacement, Affine.affineCombinationThree]
  ring1

/-- A zero-area triangle has zero original crossing at every query point.

The original vertices may coincide and the query may lie on any supporting
line. A nonzero crossing would give barycentric weights, forcing all three
side determinants to vanish with the signed area.
-/
theorem triangle_of_area_zero (point first second third : Point Rational)
    (zero : side third first second = 0) : triangle point first second third = 0 := by
  by_cases crossing : triangle point first second third = 0
  · exact crossing
  · obtain ⟨a, b, c, _, _, _, sum, reading⟩ :=
      contains_of_crossing point first second third crossing
    have sum₂ : b + c + a = 1 := (show b + c + a = a + b + c by ring1).trans sum
    have reading₂ : Affine.affineCombinationThree b second c third a first = point := by
      apply Eq.trans _ reading
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
    have sum₃ : c + a + b = 1 := (show c + a + b = a + b + c by ring1).trans sum
    have reading₃ : Affine.affineCombinationThree c third a first b second = point := by
      apply Eq.trans _ reading
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
    have area₂ : side first second third = side third first second := by
      dsimp only [side, positionDeterminant, displacement]
      ring1
    have area₃ : side second third first = side third first second := by
      dsimp only [side, positionDeterminant, displacement]
      ring1
    apply False.elim
    apply crossing
    apply triangle_of_sides_zero
    · rw [side_of_weights point first second third a b c sum reading, zero]; ring1
    · rw [side_of_weights point second third first b c a sum₂ reading₂, area₂, zero]; ring1
    · rw [side_of_weights point third first second c a b sum₃ reading₃, area₃, zero]; ring1

/-- An affine point on the original line gives zero triangle crossing.

The parameter is unrestricted; in particular bounded chord points, collapsed
endpoints and query-height ties all retain the original ordered vertices.
-/
theorem triangle_affine (point first last : Point Rational) (time : Rational) :
    triangle point first (Affine.affineCombination (1 - time) first time last) last = 0 := by
  apply triangle_of_area_zero
  dsimp only [side, positionDeterminant, displacement, Affine.affineCombination]
  ring1

/-- Subdividing an original edge at an affine point preserves its crossing.

The equality holds for every rational parameter, query and ordered endpoints.
-/
theorem edge_subdivision_affine (point first last : Point Rational) (time : Rational) :
    edge point first (Affine.affineCombination (1 - time) first time last) +
      edge point (Affine.affineCombination (1 - time) first time last) last =
        edge point first last := by
  rw [edge_subdivision, triangle_affine]
  ring1

/-- A triangle member on an original side's line lies on that bounded edge when the area is nonzero.

The parameter uses the original nonnegative barycentric weights. The nonzero
signed area forces the opposite weight to vanish, including at endpoints.
-/
theorem segment_of_member_side_zero (point first second third : Point Rational)
    (member : LiesOnTriangle point first second third) (areaNonzero : side third first second ≠ 0)
    (zero : side point first second = 0) :
    ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time second = point := by
  obtain ⟨a, b, c, ha, hb, _, sum, reading⟩ := member
  have s₁ := side_of_weights point first second third a b c sum reading
  have cZero : c = 0 := by
    apply Fraction.mul_left_cancel_of_nonzero areaNonzero
    calc
      side third first second * c = c * side third first second := by ring1
      _ = 0 := s₁.symm.trans zero
      _ = side third first second * 0 := by ring1
  have ab : a + b = 1 := by simpa only [cZero, add_zero] using sum
  have aEq : a = 1 - b := by
    calc
      a = (a + b) - b := by ring1
      _ = 1 - b := by rw [ab]
  refine ⟨b, hb, ?_, ?_⟩
  · apply Arithmetic.le_of_sub_nonneg_direct
    rw [← aEq]
    exact ha
  · apply Eq.trans _ reading
    rw [aEq, cZero]
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- A nonzero crossing and a zero original side locate the query on that finite edge.

The crossing excludes zero signed area, and the original nonnegative
barycentric weights then give a bounded edge parameter.
-/
theorem segment_of_crossing_side_zero (point first second third : Point Rational)
    (nonzero : triangle point first second third ≠ 0) (zero : side point first second = 0) :
    ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time second = point := by
  have member := contains_of_crossing point first second third nonzero
  have weights := member
  obtain ⟨a, b, c, _, _, _, sum, reading⟩ := weights
  have sum₂ : b + c + a = 1 := (show b + c + a = a + b + c by ring1).trans sum
  have reading₂ : Affine.affineCombinationThree b second c third a first = point := by
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have s₂ := side_of_weights point second third first b c a sum₂ reading₂
  have sum₃ : c + a + b = 1 := (show c + a + b = a + b + c by ring1).trans sum
  have reading₃ : Affine.affineCombinationThree c third a first b second = point := by
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have s₃ := side_of_weights point third first second c a b sum₃ reading₃
  have area₂ : side first second third = side third first second := by
    dsimp only [side, positionDeterminant, displacement]
    ring1
  have area₃ : side second third first = side third first second := by
    dsimp only [side, positionDeterminant, displacement]
    ring1
  have areaNonzero : side third first second ≠ 0 := by
    intro areaZero
    apply nonzero
    apply triangle_of_sides_zero point first second third
    · exact zero
    · rw [s₂, area₂, areaZero]; ring1
    · rw [s₃, area₃, areaZero]; ring1
  exact segment_of_member_side_zero point first second third member areaNonzero zero

/-- A nondegenerate triangle member away from its original edges has strictly oriented sides.

The sides and signed area use the supplied vertices in their original cyclic
order. Edge avoidance concerns bounded affine segments, including endpoints.
-/
theorem strict_sides_of_member_avoiding_edges_of_area_ne_zero
    (point first second third : Point Rational) (member : LiesOnTriangle point first second third)
    (areaNonzero : side third first second ≠ 0)
    (firstAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time second = point)
    (secondAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) second time third = point)
    (thirdAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) third time first = point) :
    (0 < side third first second ∧ 0 < side point first second ∧
      0 < side point second third ∧ 0 < side point third first) ∨
    (side third first second < 0 ∧ side point first second < 0 ∧
      side point second third < 0 ∧ side point third first < 0) := by
  have area₂ : side first second third = side third first second := by
    dsimp only [side, positionDeterminant, displacement]
    ring1
  have area₃ : side second third first = side third first second := by
    dsimp only [side, positionDeterminant, displacement]
    ring1
  have firstNonzero : side point first second ≠ 0 := fun zero =>
    firstAvoid (segment_of_member_side_zero point first second third member areaNonzero zero)
  have secondNonzero : side point second third ≠ 0 := fun zero =>
    secondAvoid (segment_of_member_side_zero point second third first member.rotate
      (fun h => areaNonzero (area₂.symm.trans h)) zero)
  have thirdNonzero : side point third first ≠ 0 := fun zero =>
    thirdAvoid (segment_of_member_side_zero point third first second member.rotate.rotate
      (fun h => areaNonzero (area₃.symm.trans h)) zero)
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := member
  have s₁ := side_of_weights point first second third a b c sum reading
  have sum₂ : b + c + a = 1 := (show b + c + a = a + b + c by ring1).trans sum
  have reading₂ : Affine.affineCombinationThree b second c third a first = point := by
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have s₂ := side_of_weights point second third first b c a sum₂ reading₂
  have sum₃ : c + a + b = 1 := (show c + a + b = a + b + c by ring1).trans sum
  have reading₃ : Affine.affineCombinationThree c third a first b second = point := by
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have s₃ := side_of_weights point third first second c a b sum₃ reading₃
  rw [area₂] at s₂
  rw [area₃] at s₃
  by_cases positive : 0 < side third first second
  · apply Or.inl
    refine ⟨positive, ?_, ?_, ?_⟩
    · exact lt_of_le_of_ne (s₁.symm ▸ Arithmetic.mul_nonneg_direct hc positive.le) (Ne.symm firstNonzero)
    · exact lt_of_le_of_ne (s₂.symm ▸ Arithmetic.mul_nonneg_direct ha positive.le) (Ne.symm secondNonzero)
    · exact lt_of_le_of_ne (s₃.symm ▸ Arithmetic.mul_nonneg_direct hb positive.le) (Ne.symm thirdNonzero)
  · have negative : side third first second < 0 :=
      lt_of_le_of_ne (Arithmetic.le_of_not_gt_direct positive) areaNonzero
    apply Or.inr
    refine ⟨negative, ?_, ?_, ?_⟩
    · apply lt_of_le_of_ne _ firstNonzero
      rw [s₁]
      simpa only [zero_mul] using Arithmetic.mul_le_mul_of_nonpositive_right hc negative.le
    · apply lt_of_le_of_ne _ secondNonzero
      rw [s₂]
      simpa only [zero_mul] using Arithmetic.mul_le_mul_of_nonpositive_right ha negative.le
    · apply lt_of_le_of_ne _ thirdNonzero
      rw [s₃]
      simpa only [zero_mul] using Arithmetic.mul_le_mul_of_nonpositive_right hb negative.le

/-- A triangle member away from all three original bounded edges has nonzero signed area.

The degenerate case places every member on one of those original edges, even
when vertices coincide. No crossing or orientation assumption is needed.
-/
theorem area_ne_zero_of_member_avoiding_edges
    (point first second third : Point Rational) (member : LiesOnTriangle point first second third)
    (firstAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time second = point)
    (secondAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) second time third = point)
    (thirdAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) third time first = point) :
    side third first second ≠ 0 := by
  intro zero
  obtain ⟨time, lo, hi, firstEdge | secondEdge | thirdEdge⟩ :=
    LiesOnTriangle.zero_area_edge zero member
  · exact firstAvoid ⟨time, lo, hi, firstEdge⟩
  · exact secondAvoid ⟨time, lo, hi, secondEdge⟩
  · exact thirdAvoid ⟨time, lo, hi, thirdEdge⟩

/-- A triangle member away from its original bounded edges has strictly oriented sides.

The signed area and all three strict side signs use the original vertices in
cyclic order. Both orientations are covered, without a crossing assumption.
-/
theorem strict_sides_of_member_avoiding_edges
    (point first second third : Point Rational) (member : LiesOnTriangle point first second third)
    (firstAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time second = point)
    (secondAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) second time third = point)
    (thirdAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) third time first = point) :
    (0 < side third first second ∧ 0 < side point first second ∧
      0 < side point second third ∧ 0 < side point third first) ∨
    (side third first second < 0 ∧ side point first second < 0 ∧
      side point second third < 0 ∧ side point third first < 0) :=
  strict_sides_of_member_avoiding_edges_of_area_ne_zero point first second third member
    (area_ne_zero_of_member_avoiding_edges point first second third member
      firstAvoid secondAvoid thirdAvoid) firstAvoid secondAvoid thirdAvoid

/-- A nonzero crossing away from the three original closed edges has uniform strict side signs.

Each avoidance hypothesis excludes bounded affine parameters on the actual
edge, including its endpoints; no supporting-line avoidance is assumed.
-/
theorem strict_sides_of_crossing_avoiding_edges (point first second third : Point Rational)
    (nonzero : triangle point first second third ≠ 0)
    (firstAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time second = point)
    (secondAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) second time third = point)
    (thirdAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) third time first = point) :
    (0 < side point first second ∧ 0 < side point second third ∧ 0 < side point third first) ∨
      (side point first second < 0 ∧ side point second third < 0 ∧ side point third first < 0) := by
  have rotated := triangle_rotate_nonzero point first second third nonzero
  have rotatedTwice := triangle_rotate_nonzero point second third first rotated
  apply strict_sides_of_crossing point first second third nonzero
  · intro zero
    exact firstAvoid (segment_of_crossing_side_zero point first second third nonzero zero)
  · intro zero
    exact secondAvoid (segment_of_crossing_side_zero point second third first rotated zero)
  · intro zero
    exact thirdAvoid (segment_of_crossing_side_zero point third first second rotatedTwice zero)

end Purelib.Geometry.Triangles.Crossing
