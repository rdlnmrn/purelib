module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Rational physical enclosures for switches between two original graph arcs -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

set_option genInjectivity false in
/-- A uniform symmetric ordinate modulus for two original rational graphs on their common extent.

Both arcs may move in either vertical direction. The constants bound the
actual retained original graph functions between any two ordered horizontal
positions in their admitted extent.
-/
public structure OrdinateModulus (extent : Bounds) (first second : RationalFunction 2) where
  /-- The common variation coefficient per unit horizontal distance. -/
  ceiling : Rational
  /-- The common coefficient is nonnegative. -/
  nonnegative : 0 ≤ ceiling
  /-- The original first graph's two-sided ordinate variation. -/
  first_bound : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y →
    -(ceiling * (y - x)) ≤ ordinate first y - ordinate first x ∧
      ordinate first y - ordinate first x ≤ ceiling * (y - x)
  /-- The original second graph's two-sided ordinate variation. -/
  second_bound : ∀ x y, extent.Contains x → extent.Contains y → x ≤ y →
    -(ceiling * (y - x)) ≤ ordinate second y - ordinate second x ∧
      ordinate second y - ordinate second x ≤ ceiling * (y - x)

namespace OrdinateModulus

variable {extent : Bounds} {first second : RationalFunction 2}

/-- An ordinate window contains both original graph arcs throughout the retained horizontal bracket. -/
private theorem height_bounds (modulus : OrdinateModulus extent first second)
    (crossing : UpperCrossing extent first second) (depth : Nat) {x : Rational}
    (inside : (crossing.bracket depth).interval.Contains x) :
    let span := (crossing.bracket depth).interval
    let anchor := ordinate first span.lower
    let radius := modulus.ceiling * span.width
    (anchor - 2 * radius ≤ ordinate first x ∧ ordinate first x ≤ anchor + radius) ∧
      anchor - 2 * radius ≤ ordinate second x ∧ ordinate second x ≤ anchor + radius := by
  let span := (crossing.bracket depth).interval
  let anchor := ordinate first span.lower
  let radius := modulus.ceiling * span.width
  have retained := crossing.bracket_inside depth
  have low : extent.Contains span.lower := ⟨retained.1, span.valid.trans retained.2⟩
  have high : extent.Contains span.upper := ⟨retained.1.trans span.valid, retained.2⟩
  have point : extent.Contains x := ⟨retained.1.trans inside.1, inside.2.trans retained.2⟩
  have nonnegative : 0 ≤ radius := Arithmetic.mul_nonneg_direct modulus.nonnegative
    (Arithmetic.sub_nonneg_direct span.valid)
  have lowerStep : modulus.ceiling * (x - span.lower) ≤ radius :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.sub_le_sub_right_direct inside.2 span.lower) modulus.nonnegative
  have upperStep : modulus.ceiling * (span.upper - x) ≤ radius :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.sub_le_sub_left_direct inside.1 span.upper) modulus.nonnegative
  have left := (crossing.bracket depth).below
  have right := (crossing.bracket depth).above
  rw [(crossing.bracket depth).lower_eq, heightDifference] at left
  rw [(crossing.bracket depth).upper_eq, heightDifference] at right
  have leftOrder : ordinate second span.lower ≤ anchor :=
    Fraction.Order.Boundary.sub_nonpositive_iff.mp left
  have rightOrder : ordinate first span.upper ≤ ordinate second span.upper :=
    Arithmetic.le_of_sub_nonneg_direct right
  have firstVariation := modulus.first_bound span.lower x low point inside.1
  have secondVariation := modulus.second_bound span.lower x low point inside.1
  have rightSecond := modulus.second_bound x span.upper point high inside.2
  have entireFirst := modulus.first_bound span.lower span.upper low high span.valid
  have firstLow : anchor - radius ≤ ordinate first x := by
    have shifted := Arithmetic.add_le_add_right_direct
      ((Arithmetic.neg_le_neg_direct lowerStep).trans firstVariation.1) anchor
    exact (show anchor - radius = -radius + anchor by ring1).trans_le
      (shifted.trans_eq (by ring1))
  have firstHigh : ordinate first x ≤ anchor + radius := by
    have shifted := Arithmetic.add_le_add_right_direct (firstVariation.2.trans lowerStep) anchor
    exact (show ordinate first x = ordinate first x - anchor + anchor by ring1).trans_le
      (shifted.trans_eq (by ring1))
  have lastFirstLow : anchor - radius ≤ ordinate first span.upper := by
    have shifted := Arithmetic.add_le_add_right_direct entireFirst.1 anchor
    exact (show anchor - radius = -radius + anchor by ring1).trans_le
      (shifted.trans_eq (by ring1))
  have secondLow : ordinate second span.upper - radius ≤ ordinate second x := by
    have shifted := Arithmetic.sub_le_sub_left_direct (rightSecond.2.trans upperStep)
      (ordinate second span.upper)
    exact shifted.trans_eq (by ring1)
  have secondHigh : ordinate second x ≤ anchor + radius := by
    have shifted := Arithmetic.add_le_add_right_direct (secondVariation.2.trans lowerStep)
      (ordinate second span.lower)
    exact (show ordinate second x = ordinate second x - ordinate second span.lower +
      ordinate second span.lower by ring1).trans_le (shifted.trans
        ((Arithmetic.add_le_add_direct (Basic.le_refl radius) leftOrder).trans_eq (by ring1)))
  refine ⟨⟨?_, firstHigh⟩, ?_, secondHigh⟩
  · exact ((Arithmetic.sub_le_sub_left_direct
      (show radius ≤ 2 * radius from calc
        _ = 0 + radius := by ring1
        _ ≤ radius + radius := Arithmetic.add_le_add_right_direct nonnegative radius
        _ = _ := by ring1) anchor)).trans firstLow
  · have shifted := Arithmetic.sub_le_sub_right_direct (lastFirstLow.trans rightOrder) radius
    exact (show anchor - 2 * radius = anchor - radius - radius by ring1).trans_le (shifted.trans secondLow)

/-- Enclose both original arc fragments using the actual sign bracket and a common ordinate modulus.

The vertical window has height three times the common ordinate modulus
times the retained bracket width. Its lower end allows either original arc
to move downward, including a decreasing and an increasing pair.
-/
@[expose] public def enclosure (modulus : OrdinateModulus extent first second)
    (crossing : UpperCrossing extent first second) (depth : Nat) : Box :=
  let span := (crossing.bracket depth).interval
  let anchor := ordinate first span.lower
  let radius := modulus.ceiling * span.width
  have radiusNonnegative : 0 ≤ radius :=
    Arithmetic.mul_nonneg_direct modulus.nonnegative (Arithmetic.sub_nonneg_direct span.valid)
  ⟨span.lower, span.upper, anchor - 2 * radius, anchor + radius, span.valid,
    (Arithmetic.sub_le_sub_left_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) radiusNonnegative) anchor).trans
      ((show anchor - (0 : Rational) = anchor + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl anchor) radiusNonnegative))⟩

/-- The actual original arc fragments occur inside that one shared finite physical enclosure. -/
public theorem arcs_inside (modulus : OrdinateModulus extent first second)
    (crossing : UpperCrossing extent first second) (depth : Nat) {x : Rational}
    (inside : (crossing.bracket depth).interval.Contains x) :
    (modulus.enclosure crossing depth).Contains ⟨x, ordinate first x⟩ ∧
      (modulus.enclosure crossing depth).Contains ⟨x, ordinate second x⟩ := by
  have height := height_bounds modulus crossing depth inside
  exact ⟨⟨inside.1, inside.2, height.1.1, height.1.2⟩, ⟨inside.1, inside.2, height.2.1, height.2.2⟩⟩

/-- The physical enclosure has the exact quadratic area controlled by the retained parameter width. -/
public theorem enclosure_content (modulus : OrdinateModulus extent first second)
    (crossing : UpperCrossing extent first second) (depth : Nat) :
    Box.Content.boxContent (modulus.enclosure crossing depth) =
      3 * modulus.ceiling * (crossing.bracket depth).interval.width ^ 2 := by
  dsimp only [enclosure, Box.Content.boxContent, Box.widthX, Box.widthY, Bounds.width]
  ring1

/-- Actual region membership and a rationally switched region can disagree only in the retained enclosure. -/
public theorem mem_enclosure_of_different (modulus : OrdinateModulus extent first second)
    (crossing : UpperCrossing extent first second) (depth : Nat)
    {marker : Rational} (markerInside : (crossing.bracket depth).interval.Contains marker)
    (point : Canonical) (within : extent.Contains point.re)
    (different : ¬ (point.im ≤ upper first second point.re ↔ point.im ≤ switched first second marker point.re)) :
    (modulus.enclosure crossing depth).Contains point :=
  crossing.mem_box_of_arc_ranges depth (modulus.enclosure crossing depth)
    (modulus.arcs_inside crossing depth) markerInside point within different

end OrdinateModulus

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
