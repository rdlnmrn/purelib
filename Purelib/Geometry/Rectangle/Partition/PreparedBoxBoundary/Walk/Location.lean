module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact affine clocks on the original dyadic rectangle boundary -/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine (line)
open PreparedBoxPartitions (halfLower halfUpper highHalf highHalf_contains half_proper)

/-- An original directed boundary edge and the exact clock at which it reads the point. -/
abbrev Located (edges : List Edge) (point : Canonical) :=
  (edge : {value : Edge // value ∈ edges}) ×
    {clock : Rational // (0 ≤ clock ∧ clock ≤ 1) ∧ line edge.val.1 (edge.val.2 - edge.val.1) clock = point}

/-- The normalized coordinate restores the supplied point on its original interval. -/
private theorem fraction_read {lower upper : Rational} (proper : lower < upper) (point : Rational) :
    lower + ((point - lower) / (upper - lower)) * (upper - lower) = point :=
  (congrArg (fun offset => lower + offset)
    (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct proper).ne')).trans (by ring1)

/-- Locate the exact original horizontal boundary subedge at any bounded rational coordinate.

The same dyadic half selector chooses the interval at each depth. At the
leaf the normalized coordinate pays the original affine clock.
-/
def locateHorizontal (depth : Nat) (lower upper height coordinate : Rational) (proper : lower < upper)
    (inside : lower ≤ coordinate ∧ coordinate ≤ upper) :
    Located (horizontalEdges depth lower upper height) ⟨coordinate, height⟩ := by
  induction depth generalizing lower upper with
  | zero =>
    let source : Canonical := ⟨lower, height⟩
    let target : Canonical := ⟨upper, height⟩
    let clock := (coordinate - lower) / (upper - lower)
    have read : line source (target - source) clock = (⟨coordinate, height⟩ : Canonical) := by
      apply Gaussian.Basic.ext
      · change lower + (clock * (upper - lower) - 0 * (height - height)) = coordinate
        exact (show lower + (clock * (upper - lower) - 0 * (height - height)) =
          lower + clock * (upper - lower) by ring1).trans (fraction_read proper coordinate)
      · exact Purelib.Geometry.Rational.Affine.Segment.line_im_of_eq source target rfl clock
    exact ⟨⟨(source, target), .head []⟩, clock, Field.fraction_inside proper inside, read⟩
  | succ depth locate =>
    let high := highHalf lower upper coordinate
    have bounded : halfLower lower upper high ≤ coordinate ∧ coordinate ≤ halfUpper lower upper high :=
      highHalf_contains inside
    have strict := half_proper proper high
    let strictHalf := fun half : Bool => halfLower lower upper half < halfUpper lower upper half
    let boundsHalf := fun half : Bool =>
      halfLower lower upper half ≤ coordinate ∧ coordinate ≤ halfUpper lower upper half
    cases half : high with
    | false =>
      let hit := locate lower (PreparedBoxPartitions.midpoint lower upper)
        (Eq.mp (congrArg strictHalf half) strict) (Eq.mp (congrArg boundsHalf half) bounded)
      exact ⟨⟨hit.1.val, Membership.mem_append.mpr (.inl hit.1.property)⟩, hit.2⟩
    | true =>
      let hit := locate (PreparedBoxPartitions.midpoint lower upper) upper
        (Eq.mp (congrArg strictHalf half) strict) (Eq.mp (congrArg boundsHalf half) bounded)
      exact ⟨⟨hit.1.val, Membership.mem_append.mpr (.inr hit.1.property)⟩, hit.2⟩

/-- Locate the exact original vertical boundary subedge at any bounded rational coordinate.

The same dyadic half selector chooses the interval at each depth. At the
leaf the normalized coordinate pays the original upward affine clock.
-/
def locateVertical (depth : Nat) (horizontal lower upper coordinate : Rational) (proper : lower < upper)
    (inside : lower ≤ coordinate ∧ coordinate ≤ upper) :
    Located (verticalEdges depth horizontal lower upper) ⟨horizontal, coordinate⟩ := by
  induction depth generalizing lower upper with
  | zero =>
    let source : Canonical := ⟨horizontal, lower⟩
    let target : Canonical := ⟨horizontal, upper⟩
    let clock := (coordinate - lower) / (upper - lower)
    have read : line source (target - source) clock = (⟨horizontal, coordinate⟩ : Canonical) := by
      apply Gaussian.Basic.ext
      · exact Purelib.Geometry.Rational.Affine.Segment.line_re_of_eq source target rfl clock
      · change lower + (clock * (upper - lower) + 0 * (horizontal - horizontal)) = coordinate
        exact (show lower + (clock * (upper - lower) + 0 * (horizontal - horizontal)) =
          lower + clock * (upper - lower) by ring1).trans (fraction_read proper coordinate)
    exact ⟨⟨(source, target), .head []⟩, clock, Field.fraction_inside proper inside, read⟩
  | succ depth locate =>
    let high := highHalf lower upper coordinate
    have bounded : halfLower lower upper high ≤ coordinate ∧ coordinate ≤ halfUpper lower upper high :=
      highHalf_contains inside
    have strict := half_proper proper high
    let strictHalf := fun half : Bool => halfLower lower upper half < halfUpper lower upper half
    let boundsHalf := fun half : Bool =>
      halfLower lower upper half ≤ coordinate ∧ coordinate ≤ halfUpper lower upper half
    cases half : high with
    | false =>
      let hit := locate lower (PreparedBoxPartitions.midpoint lower upper)
        (Eq.mp (congrArg strictHalf half) strict) (Eq.mp (congrArg boundsHalf half) bounded)
      exact ⟨⟨hit.1.val, Membership.mem_append.mpr (.inl hit.1.property)⟩, hit.2⟩
    | true =>
      let hit := locate (PreparedBoxPartitions.midpoint lower upper) upper
        (Eq.mp (congrArg strictHalf half) strict) (Eq.mp (congrArg boundsHalf half) bounded)
      exact ⟨⟨hit.1.val, Membership.mem_append.mpr (.inr hit.1.property)⟩, hit.2⟩

/-- Reversing a located boundary occurrence reads the same point at the complementary clock. -/
def Located.reverse {edges : List Edge} {point : Canonical} (located : Located edges point) :
    Located (reverseEdges edges) point := by
  let edge := located.1.val
  let clock := located.2.val
  have unit : 0 ≤ 1 - clock ∧ 1 - clock ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct located.2.property.1.2,
      (Arithmetic.sub_le_sub_left_direct located.2.property.1.1 1).trans_eq (by ring1)⟩
  have read : line edge.2 (edge.1 - edge.2) (1 - clock) = point :=
    (Purelib.Geometry.Rational.Affine.Segment.line_reverse _ _ _).trans
      ((congrArg (line edge.1 (edge.2 - edge.1)) (by ring1)).trans located.2.property.2)
  exact ⟨⟨edge.swap, (mem_reverseEdges edges edge).mpr located.1.property⟩, 1 - clock, unit, read⟩

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

end
