module

public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Triangles.Crossing.Side
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Executable rational triangle containment

The decision retains the actual rational weights at the original vertices,
including for collinear and coincident triangles. Each negative result proves
that the original barycentric proposition has no witness.
-/

public section

namespace Purelib.Geometry.Triangles.LiesOnTriangle

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles.Crossing (side)

set_option genInjectivity false in
/-- One retained nonnegative rational barycentric coordinate. -/
structure NonnegativeWeight where
  /-- The rational barycentric coordinate. -/
  value : Rational
  /-- The coordinate is nonnegative. -/
  nonnegative : 0 ≤ value

constructive_injectivity NonnegativeWeight

set_option genInjectivity false in
/-- A displayed nonnegative barycentric witness at the original point and vertices. -/
structure Weights (point first second third : Point Rational) where
  /-- Nonnegative weight of the first vertex. -/
  firstEntry : NonnegativeWeight
  /-- Nonnegative weight of the second vertex. -/
  secondEntry : NonnegativeWeight
  /-- Nonnegative weight of the third vertex. -/
  thirdEntry : NonnegativeWeight
  /-- The original weights sum to one. -/
  normalized : firstEntry.value + secondEntry.value + thirdEntry.value = 1
  /-- The original affine combination is the supplied point. -/
  readback : Affine.affineCombinationThree firstEntry.value first secondEntry.value second
    thirdEntry.value third = point

constructive_injectivity Weights

namespace Weights

/-- Weight of the first vertex. -/
abbrev firstWeight {point first second third : Point Rational}
    (weights : Weights point first second third) : Rational := weights.firstEntry.value

/-- Weight of the second vertex. -/
abbrev secondWeight {point first second third : Point Rational}
    (weights : Weights point first second third) : Rational := weights.secondEntry.value

/-- Weight of the third vertex. -/
abbrev thirdWeight {point first second third : Point Rational}
    (weights : Weights point first second third) : Rational := weights.thirdEntry.value

/-- The first weight is nonnegative. -/
theorem firstNonnegative {point first second third : Point Rational}
    (weights : Weights point first second third) : 0 ≤ weights.firstWeight := weights.firstEntry.nonnegative

/-- The second weight is nonnegative. -/
theorem secondNonnegative {point first second third : Point Rational}
    (weights : Weights point first second third) : 0 ≤ weights.secondWeight := weights.secondEntry.nonnegative

/-- The third weight is nonnegative. -/
theorem thirdNonnegative {point first second third : Point Rational}
    (weights : Weights point first second third) : 0 ≤ weights.thirdWeight := weights.thirdEntry.nonnegative

end Weights

/-- The retained weights prove membership in the original triangle. -/
theorem Weights.contains {point first second third : Point Rational}
    (weights : Weights point first second third) : LiesOnTriangle point first second third :=
  ofWeights point first second third weights.firstWeight weights.secondWeight weights.thirdWeight
    weights.firstNonnegative weights.secondNonnegative weights.thirdNonnegative
    weights.normalized weights.readback

/-- Check three supplied rational weights against the complete original barycentric contract. -/
@[expose] def checkWeights (point first second third : Point Rational) (a b c : Rational) :
    Option (Weights point first second third) :=
  if h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      Affine.affineCombinationThree a first b second c third = point then
    some ⟨⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩
  else none

/-- A supplied correct candidate is retained by the checker. -/
theorem checkWeights_of_valid (point first second third : Point Rational) (a b c : Rational)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a + b + c = 1)
    (reading : Affine.affineCombinationThree a first b second c third = point) :
    (checkWeights point first second third a b c).isSome = true := by
  have valid : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      Affine.affineCombinationThree a first b second c third = point := ⟨ha, hb, hc, sum, reading⟩
  unfold checkWeights
  rw [dite_eq_left valid]
  rfl

open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

/-- The opposite side determinants recover normalized coordinates at a nonzero area. -/
theorem candidate_eq (point first second third : Point Rational) (a b c : Rational)
    (sum : a + b + c = 1)
    (reading : Affine.affineCombinationThree a first b second c third = point)
    (nonzero : side third first second ≠ 0) :
    side point second third / side third first second = a ∧
      side point third first / side third first second = b ∧
      side point first second / side third first second = c := by
  have aEq : a = 1 - b - c := by
    calc
      _ = (a + b + c) - b - c := by ring1
      _ = _ := by rewrite [sum]; rfl
  have firstReading : side point second third = a * side third first second := by
    rewrite [← reading, aEq]
    dsimp only [side, positionDeterminant, displacement, Affine.affineCombinationThree]
    ring1
  have secondReading : side point third first = b * side third first second := by
    rewrite [← reading, aEq]
    dsimp only [side, positionDeterminant, displacement, Affine.affineCombinationThree]
    ring1
  have thirdReading : side point first second = c * side third first second := by
    rewrite [← reading, aEq]
    dsimp only [side, positionDeterminant, displacement, Affine.affineCombinationThree]
    ring1
  exact ⟨Fraction.Field.mul_right_cancel_of_ne nonzero
      ((Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).trans firstReading),
    Fraction.Field.mul_right_cancel_of_ne nonzero
      ((Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).trans secondReading),
    Fraction.Field.mul_right_cancel_of_ne nonzero
      ((Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).trans thirdReading)⟩

/-- The signed-area quotients satisfy the complete witness contract for every member. -/
theorem candidate_valid (point first second third : Point Rational)
    (nonzero : side third first second ≠ 0) (member : LiesOnTriangle point first second third) :
    let a := side point second third / side third first second
    let b := side point third first / side third first second
    let c := side point first second / side third first second
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      Affine.affineCombinationThree a first b second c third = point := by
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := member
  have eqs := candidate_eq point first second third a b c sum reading nonzero
  dsimp only
  rw [eqs.1, eqs.2.1, eqs.2.2]
  exact ⟨ha, hb, hc, sum, reading⟩

open Purelib.Data.Rat.Fraction.Order

/-- A normalized nonnegative weighted mean lies between bounds on all three terms. -/
theorem weighted_bounds (a b c lower middle upper : Rational)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a + b + c = 1)
    (lowerMiddle : lower ≤ middle) (lowerUpper : lower ≤ upper)
    (middleUpper : middle ≤ upper) :
    lower ≤ a * lower + b * middle + c * upper ∧
      a * lower + b * middle + c * upper ≤ upper := by
  have lowerDiff : 0 ≤ b * (middle - lower) + c * (upper - lower) :=
    Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct hb (Arithmetic.sub_nonneg_direct lowerMiddle))
      (Arithmetic.mul_nonneg_direct hc (Arithmetic.sub_nonneg_direct lowerUpper))
  have upperDiff : 0 ≤ a * (upper - lower) + b * (upper - middle) :=
    Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct ha (Arithmetic.sub_nonneg_direct lowerUpper))
      (Arithmetic.mul_nonneg_direct hb (Arithmetic.sub_nonneg_direct middleUpper))
  constructor
  · apply Arithmetic.le_of_sub_nonneg_direct
    apply lowerDiff.trans_eq
    calc
      _ = a * lower + b * middle + c * upper - (a + b + c) * lower := by ring1
      _ = _ := by rewrite [sum]; ring1
  · apply Arithmetic.le_of_sub_nonneg_direct
    apply upperDiff.trans_eq
    calc
      _ = (a + b + c) * upper - (a * lower + b * middle + c * upper) := by ring1
      _ = _ := by rewrite [sum]; ring1

/-- The x coordinate of an original barycentric member stays within ordered original vertices. -/
theorem member_x_bounds {point first second third : Point Rational}
    (member : LiesOnTriangle point first second third)
    (firstSecond : first.x ≤ second.x) (firstThird : first.x ≤ third.x)
    (secondThird : second.x ≤ third.x) : first.x ≤ point.x ∧ point.x ≤ third.x := by
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := member
  have projected := congrArg Point.x reading
  change a * first.x + b * second.x + c * third.x = point.x at projected
  have bounds := weighted_bounds a b c first.x second.x third.x ha hb hc sum
    firstSecond firstThird secondThird
  exact ⟨bounds.1.trans_eq projected, projected.symm.trans_le bounds.2⟩

/-- The y coordinate of an original barycentric member stays within ordered original vertices. -/
theorem member_y_bounds {point first second third : Point Rational}
    (member : LiesOnTriangle point first second third)
    (firstSecond : first.y ≤ second.y) (firstThird : first.y ≤ third.y)
    (secondThird : second.y ≤ third.y) : first.y ≤ point.y ∧ point.y ≤ third.y := by
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := member
  have projected := congrArg Point.y reading
  change a * first.y + b * second.y + c * third.y = point.y at projected
  have bounds := weighted_bounds a b c first.y second.y third.y ha hb hc sum
    firstSecond firstThird secondThird
  exact ⟨bounds.1.trans_eq projected, projected.symm.trans_le bounds.2⟩

/-- On a zero-area original triangle, a member lies on the first-to-third supporting line. -/
theorem member_first_third_side_zero {point first second third : Point Rational}
    (member : LiesOnTriangle point first second third)
    (areaZero : side third first second = 0) : side point first third = 0 := by
  obtain ⟨a, b, c, _, _, _, sum, reading⟩ := member
  have aEq : a = 1 - b - c := by
    calc
      _ = (a + b + c) - b - c := by ring1
      _ = _ := by rewrite [sum]; rfl
  have sideReading : side point first third = -b * side third first second := by
    rewrite [← reading, aEq]
    dsimp only [side, positionDeterminant, displacement, Affine.affineCombinationThree]
    ring1
  rewrite [areaZero] at sideReading
  exact sideReading.trans (by ring1)

/-- A bounded coordinate and its collinear companion determine the same segment parameter. -/
theorem segment_parameter (low high value lowOther highOther valueOther : Rational)
    (increasing : low < high) (lower : low ≤ value) (upper : value ≤ high)
    (collinear : (valueOther - lowOther) * (high - low) =
      (value - low) * (highOther - lowOther)) :
    let t := (value - low) / (high - low)
    0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * low + t * high = value ∧
      (1 - t) * lowOther + t * highOther = valueOther := by
  let t := (value - low) / (high - low)
  have positive := Arithmetic.sub_pos_direct increasing
  have tNonnegative : 0 ≤ t := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct lower) positive.le
  have tUpper : t ≤ 1 := by
    apply (Field.div_le_iff_pos positive).mpr
    have sub := Arithmetic.sub_le_sub_right_direct upper low
    exact sub.trans_eq (by ring1)
  have tReading : t * (high - low) = value - low :=
    Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  have otherReading : t * (highOther - lowOther) = valueOther - lowOther := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      _ = (t * (high - low)) * (highOther - lowOther) := by ring1
      _ = (value - low) * (highOther - lowOther) := by rewrite [tReading]; rfl
      _ = (valueOther - lowOther) * (high - low) := collinear.symm
  have firstReading : (1 - t) * low + t * high = value := by
    calc
      _ = low + t * (high - low) := by ring1
      _ = low + (value - low) := by rewrite [tReading]; rfl
      _ = _ := by ring1
  have secondReading : (1 - t) * lowOther + t * highOther = valueOther := by
    calc
      _ = lowOther + t * (highOther - lowOther) := by ring1
      _ = lowOther + (valueOther - lowOther) := by rewrite [otherReading]; rfl
      _ = _ := by ring1
  exact ⟨tNonnegative, tUpper, firstReading, secondReading⟩

/-- Bounded x coordinates reconstruct a member on the original first-to-third edge. -/
theorem edge_x_candidate {point first second third : Point Rational}
    (member : LiesOnTriangle point first second third)
    (areaZero : side third first second = 0)
    (increasing : first.x < third.x) (lower : first.x ≤ point.x) (upper : point.x ≤ third.x) :
    let t := (point.x - first.x) / (third.x - first.x)
    0 ≤ 1 - t ∧ 0 ≤ (0 : Rational) ∧ 0 ≤ t ∧ (1 - t) + 0 + t = 1 ∧
      Affine.affineCombinationThree (1 - t) first 0 second t third = point := by
  have sideZero := member_first_third_side_zero member areaZero
  have collinear : (point.y - first.y) * (third.x - first.x) =
      (point.x - first.x) * (third.y - first.y) := by
    dsimp only [side, positionDeterminant, displacement] at sideZero
    calc
      _ = ((third.x - first.x) * (point.y - first.y) -
          (point.x - first.x) * (third.y - first.y)) +
          (point.x - first.x) * (third.y - first.y) := by ring1
      _ = _ := by rewrite [sideZero]; ring1
  have param := segment_parameter first.x third.x point.x first.y third.y point.y
    increasing lower upper collinear
  dsimp only at param ⊢
  refine ⟨Arithmetic.sub_nonneg_direct param.2.1, by decide, param.1, by ring1, ?_⟩
  apply Point.ext
  · change (1 - _) * first.x + 0 * second.x + _ * third.x = point.x
    exact (show (1 - _) * first.x + 0 * second.x + _ * third.x =
      (1 - _) * first.x + _ * third.x by ring1).trans param.2.2.1
  · change (1 - _) * first.y + 0 * second.y + _ * third.y = point.y
    exact (show (1 - _) * first.y + 0 * second.y + _ * third.y =
      (1 - _) * first.y + _ * third.y by ring1).trans param.2.2.2

/-- Bounded y coordinates reconstruct a member on the original first-to-third edge. -/
theorem edge_y_candidate {point first second third : Point Rational}
    (member : LiesOnTriangle point first second third)
    (areaZero : side third first second = 0)
    (increasing : first.y < third.y) (lower : first.y ≤ point.y) (upper : point.y ≤ third.y) :
    let t := (point.y - first.y) / (third.y - first.y)
    0 ≤ 1 - t ∧ 0 ≤ (0 : Rational) ∧ 0 ≤ t ∧ (1 - t) + 0 + t = 1 ∧
      Affine.affineCombinationThree (1 - t) first 0 second t third = point := by
  have sideZero := member_first_third_side_zero member areaZero
  have collinear : (point.x - first.x) * (third.y - first.y) =
      (point.y - first.y) * (third.x - first.x) := by
    dsimp only [side, positionDeterminant, displacement] at sideZero
    calc
      _ = -((third.x - first.x) * (point.y - first.y) -
          (point.x - first.x) * (third.y - first.y)) +
          (point.y - first.y) * (third.x - first.x) := by ring1
      _ = _ := by rewrite [sideZero]; ring1
  have param := segment_parameter first.y third.y point.y first.x third.x point.x
    increasing lower upper collinear
  dsimp only at param ⊢
  refine ⟨Arithmetic.sub_nonneg_direct param.2.1, by decide, param.1, by ring1, ?_⟩
  apply Point.ext
  · change (1 - _) * first.x + 0 * second.x + _ * third.x = point.x
    exact (show (1 - _) * first.x + 0 * second.x + _ * third.x =
      (1 - _) * first.x + _ * third.x by ring1).trans param.2.2.2
  · change (1 - _) * first.y + 0 * second.y + _ * third.y = point.y
    exact (show (1 - _) * first.y + 0 * second.y + _ * third.y =
      (1 - _) * first.y + _ * third.y by ring1).trans param.2.2.1

set_option genInjectivity false in
/-- A checked decision retains either the original barycentric weights or a nonmembership proof. -/
inductive Decision (point first second third : Point Rational) where
  /-- The displayed weights establish membership. -/
  | inside (weights : Weights point first second third)
  /-- The original barycentric proposition is false. -/
  | outside (notMember : ¬ LiesOnTriangle point first second third)

constructive_injectivity Decision

/-- Exchange the first two original vertices without changing the point. -/
theorem swap_member {point first second third : Point Rational}
    (member : LiesOnTriangle point first second third) : LiesOnTriangle point second first third := by
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := member
  refine ofWeights point second first third b a c hb ha hc ?_ ?_
  · exact (show b + a + c = a + b + c by ring1).trans sum
  · apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- Return an exchanged decision to its original vertex order. -/
@[expose] def swapDecision {point first second third : Point Rational}
    (result : Decision point second first third) : Decision point first second third :=
  match result with
  | .inside weights => .inside ⟨weights.secondEntry, weights.firstEntry, weights.thirdEntry,
      (show weights.secondWeight + weights.firstWeight + weights.thirdWeight =
          weights.firstWeight + weights.secondWeight + weights.thirdWeight by ring1).trans weights.normalized,
      (show Affine.affineCombinationThree weights.secondWeight first weights.firstWeight second
          weights.thirdWeight third = Affine.affineCombinationThree weights.firstWeight second
            weights.secondWeight first weights.thirdWeight third by
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1).trans weights.readback⟩
  | .outside reject => .outside (fun member => reject (swap_member member))

/-- Return a cyclically rotated decision to its original vertex order. -/
@[expose] def rotateDecision {point first second third : Point Rational}
    (result : Decision point second third first) : Decision point first second third :=
  match result with
  | .inside weights => .inside ⟨weights.thirdEntry, weights.firstEntry, weights.secondEntry,
      (show weights.thirdWeight + weights.firstWeight + weights.secondWeight =
          weights.firstWeight + weights.secondWeight + weights.thirdWeight by ring1).trans weights.normalized,
      (show Affine.affineCombinationThree weights.thirdWeight first weights.firstWeight second
          weights.secondWeight third = Affine.affineCombinationThree weights.firstWeight second
            weights.secondWeight third weights.thirdWeight first by
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1).trans weights.readback⟩
  | .outside reject => .outside (fun member => reject member.rotate)

/-- The cyclically rotated original triangle has the same signed area. -/
theorem area_rotate (first second third : Point Rational) :
    side first second third = side third first second := by
  dsimp only [side, positionDeterminant, displacement]
  ring1

/-- Exchanging two original vertices negates the signed area. -/
theorem area_swap (first second third : Point Rational) :
    side third second first = -side third first second := by
  exact Purelib.Geometry.Triangles.Crossing.side_reverse third first second

/-- A membership witness at three coincident vertices identifies the point. -/
theorem member_collapsed {point first second third : Point Rational}
    (member : LiesOnTriangle point first second third)
    (secondEq : second = first) (thirdEq : third = first) : point = first := by
  obtain ⟨a, b, c, _, _, _, sum, reading⟩ := member
  rewrite [secondEq, thirdEq] at reading
  have firstWeight : a = 1 - b - c := by
    calc
      _ = (a + b + c) - b - c := by ring1
      _ = _ := by rewrite [sum]; rfl
  apply Eq.trans reading.symm
  rewrite [firstWeight]
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- Decide an original triangle whose three vertices coincide. -/
@[expose] def decideCollapsed (point first second third : Point Rational)
    (secondEq : second = first) (thirdEq : third = first) : Decision point first second third :=
  if h : point = first then
    .inside ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by ring1, by
      rewrite [h]
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1⟩
  else .outside (fun member => h (member_collapsed member secondEq thirdEq))

/-- Decide a zero-area triangle with its x coordinates ordered and distinct at the endpoints. -/
@[expose] def decideOrderedX (point first second third : Point Rational)
    (areaZero : side third first second = 0)
    (firstSecond : first.x ≤ second.x) (firstThird : first.x ≤ third.x)
    (secondThird : second.x ≤ third.x) (increasing : first.x < third.x) :
    Decision point first second third :=
  let t := (point.x - first.x) / (third.x - first.x)
  if h : 0 ≤ 1 - t ∧ 0 ≤ (0 : Rational) ∧ 0 ≤ t ∧ (1 - t) + 0 + t = 1 ∧
      Affine.affineCombinationThree (1 - t) first 0 second t third = point then
    .inside ⟨⟨1 - t, h.1⟩, ⟨0, h.2.1⟩, ⟨t, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩
  else .outside (fun member =>
    let bounds := member_x_bounds member firstSecond firstThird secondThird
    h (edge_x_candidate member areaZero increasing bounds.1 bounds.2))

/-- Decide a zero-area triangle with its y coordinates ordered and distinct at the endpoints. -/
@[expose] def decideOrderedY (point first second third : Point Rational)
    (areaZero : side third first second = 0)
    (firstSecond : first.y ≤ second.y) (firstThird : first.y ≤ third.y)
    (secondThird : second.y ≤ third.y) (increasing : first.y < third.y) :
    Decision point first second third :=
  let t := (point.y - first.y) / (third.y - first.y)
  if h : 0 ≤ 1 - t ∧ 0 ≤ (0 : Rational) ∧ 0 ≤ t ∧ (1 - t) + 0 + t = 1 ∧
      Affine.affineCombinationThree (1 - t) first 0 second t third = point then
    .inside ⟨⟨1 - t, h.1⟩, ⟨0, h.2.1⟩, ⟨t, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩
  else .outside (fun member =>
    let bounds := member_y_bounds member firstSecond firstThird secondThird
    h (edge_y_candidate member areaZero increasing bounds.1 bounds.2))

/-- Zero area is retained after exchanging the first two original vertices. -/
theorem zero_swap {first second third : Point Rational}
    (zero : side third first second = 0) : side third second first = 0 := by
  rewrite [area_swap, zero]
  ring1

/-- Zero area is retained after cyclically rotating the original vertices. -/
theorem zero_rotate {first second third : Point Rational}
    (zero : side third first second = 0) : side first second third = 0 :=
  (area_rotate first second third).trans zero

/-- Sort three original vertices and transport a result back to their original order. -/
@[expose] def sortedResult (first second third : Point Rational)
    (coordinate : Point Rational → Rational)
    (result : Point Rational → Point Rational → Point Rational → Sort _)
    (swapResult : ∀ {a b c}, result b a c → result a b c)
    (rotateResult : ∀ {a b c}, result b c a → result a b c)
    (property : Point Rational → Point Rational → Point Rational → Prop)
    (swapProperty : ∀ a b c, property a b c → property b a c)
    (rotateProperty : ∀ a b c, property a b c → property b c a)
    (zero : side third first second = 0) (original : property first second third)
    (ordered : ∀ a b c, side c a b = 0 → property a b c →
      coordinate a ≤ coordinate b → coordinate a ≤ coordinate c → coordinate b ≤ coordinate c →
      result a b c) : result first second third := by
  by_cases ab : coordinate first ≤ coordinate second
  · by_cases bc : coordinate second ≤ coordinate third
    · exact ordered first second third zero original ab (ab.trans bc) bc
    · have cb := (Arithmetic.lt_of_not_ge_direct bc).le
      by_cases ac : coordinate first ≤ coordinate third
      · have zr := zero_rotate (zero_rotate zero)
        have pr := rotateProperty second third first (rotateProperty first second third original)
        exact swapResult (rotateResult (ordered first third second (zero_swap zr)
          (swapProperty third first second pr) ac ab cb))
      · have ca := (Arithmetic.lt_of_not_ge_direct ac).le
        have zr := zero_rotate (zero_rotate zero)
        have pr := rotateProperty second third first (rotateProperty first second third original)
        exact rotateResult (rotateResult (ordered third first second zr pr ca (ca.trans ab) ab))
  · have ba := (Arithmetic.lt_of_not_ge_direct ab).le
    by_cases ac : coordinate first ≤ coordinate third
    · exact swapResult (ordered second first third (zero_swap zero)
        (swapProperty first second third original) ba (ba.trans ac) ac)
    · have ca := (Arithmetic.lt_of_not_ge_direct ac).le
      by_cases bc : coordinate second ≤ coordinate third
      · exact rotateResult (ordered second third first (zero_rotate zero)
          (rotateProperty first second third original) bc ba ca)
      · have cb := (Arithmetic.lt_of_not_ge_direct bc).le
        have zs := zero_swap zero
        have ps := swapProperty first second third original
        have zr := zero_rotate (zero_rotate zs)
        have pr := rotateProperty first third second (rotateProperty second first third ps)
        exact rotateResult (swapResult (ordered third second first zr pr cb ca ba))

/-- Decide the zero-area triangle when all three original x coordinates coincide. -/
@[expose] def decideVertical (point first second third : Point Rational)
    (zero : side third first second = 0)
    (xEqual : first.x = second.x ∧ second.x = third.x) : Decision point first second third := by
  let property := fun (a b c : Point Rational) => a.x = b.x ∧ b.x = c.x
  have swapProperty : ∀ a b c, property a b c → property b a c := by
    intro a b c equal
    exact ⟨equal.1.symm, equal.1.trans equal.2⟩
  have rotateProperty : ∀ a b c, property a b c → property b c a := by
    intro a b c equal
    exact ⟨equal.2, (equal.1.trans equal.2).symm⟩
  apply sortedResult first second third Point.y (Decision point) swapDecision rotateDecision
    property swapProperty rotateProperty zero xEqual
  intro a b c area equal ab ac bc
  by_cases increasing : a.y < c.y
  · exact decideOrderedY point a b c area ab ac bc increasing
  · have ca : c.y ≤ a.y := Arithmetic.le_of_not_gt_direct increasing
    have ba : b.y ≤ a.y := bc.trans ca
    have bEq : b = a := by
      apply Point.ext
      · exact equal.1.symm
      · exact (Basic.le_antisymm _ _ ab ba).symm
    have cEq : c = a := by
      apply Point.ext
      · exact (equal.1.trans equal.2).symm
      · exact (Basic.le_antisymm _ _ ac ca).symm
    exact decideCollapsed point a b c bEq cEq

/-- Decide the zero-area triangle by ordering its original x coordinates. -/
@[expose] def decideDegenerate (point first second third : Point Rational)
    (zero : side third first second = 0) : Decision point first second third := by
  let property := fun (_ _ _ : Point Rational) => True
  have swapProperty : ∀ a b c, property a b c → property b a c := by
    intro _ _ _ _
    exact True.intro
  have rotateProperty : ∀ a b c, property a b c → property b c a := by
    intro _ _ _ _
    exact True.intro
  apply sortedResult first second third Point.x (Decision point) swapDecision rotateDecision
    property swapProperty rotateProperty zero True.intro
  intro a b c area _ ab ac bc
  by_cases increasing : a.x < c.x
  · exact decideOrderedX point a b c area ab ac bc increasing
  · have ca : c.x ≤ a.x := Arithmetic.le_of_not_gt_direct increasing
    have ba : b.x ≤ a.x := bc.trans ca
    have cb : c.x ≤ b.x := ca.trans ab
    have equalAB : a.x = b.x := Basic.le_antisymm _ _ ab ba
    have equalBC : b.x = c.x := Basic.le_antisymm _ _ bc cb
    exact decideVertical point a b c area ⟨equalAB, equalBC⟩

/-- A point has a bounded affine parameter on an oriented segment. -/
private def OnSegment (point first second : Point Rational) : Prop :=
  ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧ Affine.affineCombination (1 - t) first t second = point

/-- A bounded affine segment parameter can be reversed. -/
private theorem OnSegment.reverse {point first second : Point Rational}
    (segment : OnSegment point first second) : OnSegment point second first := by
  obtain ⟨t, nonnegative, upper, reading⟩ := segment
  refine ⟨1 - t, Arithmetic.sub_nonneg_direct upper, ?_, ?_⟩
  · apply Arithmetic.le_of_sub_nonneg_direct
    exact nonnegative.trans_eq (by ring1)
  · apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- A point lies on one of the three ordered original edges. -/
private def OnEdge (point first second third : Point Rational) : Prop :=
  OnSegment point first second ∨ OnSegment point second third ∨ OnSegment point third first

/-- Exchange the first two vertices while retaining the original oriented edges. -/
private theorem OnEdge.swap {point first second third : Point Rational}
    (edge : OnEdge point second first third) : OnEdge point first second third := by
  rcases edge with edge | edge | edge
  · exact Or.inl edge.reverse
  · exact Or.inr (Or.inr edge.reverse)
  · exact Or.inr (Or.inl edge.reverse)

/-- Rotate the vertices while retaining the original oriented edges. -/
private theorem OnEdge.rotate {point first second third : Point Rational}
    (edge : OnEdge point second third first) : OnEdge point first second third := by
  rcases edge with edge | edge | edge
  · exact Or.inr (Or.inl edge)
  · exact Or.inr (Or.inr edge)
  · exact Or.inl edge

/-- The three-weight candidate with zero middle weight yields its endpoint segment. -/
private theorem candidate_segment {point first second third : Point Rational} {t : Rational}
    (nonnegative : 0 ≤ t) (firstNonnegative : 0 ≤ 1 - t)
    (reading : Affine.affineCombinationThree (1 - t) first 0 second t third = point) :
    OnSegment point first third := by
  refine ⟨t, nonnegative, ?_, ?_⟩
  · apply Arithmetic.le_of_sub_nonneg_direct
    exact firstNonnegative
  · apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- Ordered vertical vertices admit an original-edge witness. -/
private theorem vertical_edge {point first second third : Point Rational}
    (zero : side third first second = 0) (member : LiesOnTriangle point first second third)
    (xEqual : first.x = second.x ∧ second.x = third.x) : OnEdge point first second third := by
  let property := fun (a b c : Point Rational) =>
    LiesOnTriangle point a b c ∧ a.x = b.x ∧ b.x = c.x
  have swapProperty : ∀ a b c, property a b c → property b a c := by
    intro a b c h
    exact ⟨swap_member h.1, h.2.1.symm, h.2.1.trans h.2.2⟩
  have rotateProperty : ∀ a b c, property a b c → property b c a := by
    intro a b c h
    exact ⟨h.1.rotate, h.2.2, (h.2.1.trans h.2.2).symm⟩
  apply sortedResult first second third Point.y (OnEdge point) OnEdge.swap OnEdge.rotate
    property swapProperty rotateProperty zero ⟨member, xEqual⟩
  intro a b c area h ab ac bc
  by_cases increasing : a.y < c.y
  · have bounds := member_y_bounds h.1 ab ac bc
    have candidate := edge_y_candidate h.1 area increasing bounds.1 bounds.2
    exact Or.inr (Or.inr (candidate_segment candidate.2.2.1 candidate.1 candidate.2.2.2.2).reverse)
  · have ca : c.y ≤ a.y := Arithmetic.le_of_not_gt_direct increasing
    have ba : b.y ≤ a.y := bc.trans ca
    have bEq : b = a := Point.ext h.2.1.symm (Basic.le_antisymm _ _ ab ba).symm
    have cEq : c = a := Point.ext (h.2.1.trans h.2.2).symm
      (Basic.le_antisymm _ _ ac ca).symm
    have pointEq := member_collapsed h.1 bEq cEq
    left
    refine ⟨0, by decide, by decide, ?_⟩
    rw [pointEq]
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- Every member of a zero-area triangle lies on one of its original edges.

The returned parameter is bounded by zero and one and uses the original ordered
vertices, including when some or all of the vertices coincide.
-/
theorem zero_area_edge {point first second third : Point Rational}
    (zero : side third first second = 0) (member : LiesOnTriangle point first second third) :
    ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      (Affine.affineCombination (1 - t) first t second = point ∨
       Affine.affineCombination (1 - t) second t third = point ∨
       Affine.affineCombination (1 - t) third t first = point) := by
  have edge : OnEdge point first second third := by
    let property := fun (a b c : Point Rational) => LiesOnTriangle point a b c
    apply sortedResult first second third Point.x (OnEdge point) OnEdge.swap OnEdge.rotate
      property (fun _ _ _ h => swap_member h) (fun _ _ _ h => h.rotate) zero member
    intro a b c area h ab ac bc
    by_cases increasing : a.x < c.x
    · have bounds := member_x_bounds h ab ac bc
      have candidate := edge_x_candidate h area increasing bounds.1 bounds.2
      exact Or.inr (Or.inr (candidate_segment candidate.2.2.1 candidate.1 candidate.2.2.2.2).reverse)
    · have ca : c.x ≤ a.x := Arithmetic.le_of_not_gt_direct increasing
      have ba : b.x ≤ a.x := bc.trans ca
      have cb : c.x ≤ b.x := ca.trans ab
      exact vertical_edge area h ⟨Basic.le_antisymm _ _ ab ba, Basic.le_antisymm _ _ bc cb⟩
  rcases edge with edge | edge | edge
  · obtain ⟨t, lo, hi, reading⟩ := edge
    exact ⟨t, lo, hi, Or.inl reading⟩
  · obtain ⟨t, lo, hi, reading⟩ := edge
    exact ⟨t, lo, hi, Or.inr (Or.inl reading)⟩
  · obtain ⟨t, lo, hi, reading⟩ := edge
    exact ⟨t, lo, hi, Or.inr (Or.inr reading)⟩

/-- Decide membership for a triangle with its original signed area known nonzero.

Both orientations and boundary points use the same signed-area quotients.
Success retains the actual weights; rejection proves nonmembership.
-/
@[expose] def decideNondegenerate (point first second third : Point Rational)
    (nonzero : (second.x - first.x) * (third.y - first.y) -
      (third.x - first.x) * (second.y - first.y) ≠ 0) :
    Decision point first second third :=
  let a := side point second third / side third first second
  let b := side point third first / side third first second
  let c := side point first second / side third first second
  if h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      Affine.affineCombinationThree a first b second c third = point then
    .inside ⟨⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩
  else .outside (fun member => h (candidate_valid point first second third nonzero member))

/-- Decide the original rational barycentric proposition, including degenerate triangles.

Success retains the actual nonnegative weights and their original sum and
point readback. Failure proves nonmembership for the same point and vertices.
Zero-area triangles use an original extremal edge or the coincident vertex.
-/
@[expose] def decideMembership (point first second third : Point Rational) : Decision point first second third :=
  if zero : side third first second = 0 then
    decideDegenerate point first second third zero
  else
    decideNondegenerate point first second third zero

end Purelib.Geometry.Triangles.LiesOnTriangle
