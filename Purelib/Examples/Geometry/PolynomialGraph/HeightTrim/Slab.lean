module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
public import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Directed strip enclosures at a height-dependent graph boundary -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Polygon.Vertical (Edge)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition)

set_option genInjectivity false in
/-- An original ordinate slab with the same checked level bracket at each endpoint.

Adjacent slabs can share the actual rational bracket at their common
ordinate. The endpoint equations bind each cached result to its original
fiber and bisection depth.
-/
public structure Slab (span : Bounds) (depth : Nat) where
  /-- The original ordinate range lies in the unit square. -/
  within : span.Refines unit
  /-- The original inverse bracket at the lower ordinate. -/
  lower : Bracket (fiber span.lower) (1 / 2)
  /-- The original inverse bracket at the upper ordinate. -/
  upper : Bracket (fiber span.upper) (1 / 2)
  /-- The lower bracket is the actual retained bisection result. -/
  lower_eq : lower = bracket span.lower ⟨within.1, span.valid.trans within.2⟩ depth
  /-- The upper bracket is the actual retained bisection result. -/
  upper_eq : upper = bracket span.upper ⟨within.1.trans span.valid, within.2⟩ depth

namespace Slab

variable {span : Bounds} {depth : Nat} (saved : Slab span depth)

/-- Compute the two original endpoint brackets for a specified closed ordinate interval. -/
@[expose] public def atDepth (span : Bounds) (within : span.Refines unit) (depth : Nat) : Slab span depth :=
  ⟨within, bracket span.lower ⟨within.1, span.valid.trans within.2⟩ depth,
    bracket span.upper ⟨within.1.trans span.valid, within.2⟩ depth, rfl, rfl⟩

/-- Both original bracket intervals lie in the original horizontal search interval. -/
public theorem refines : saved.lower.interval.Refines crossingSpan ∧ saved.upper.interval.Refines crossingSpan := by
  rw [saved.lower_eq, saved.upper_eq]
  exact ⟨bracket_refines _ _ _, bracket_refines _ _ _⟩

/-- Every point in either original endpoint bracket has a nonnegative horizontal coordinate. -/
public theorem inCrossing_nonnegative {x : Rational} (inside : crossingSpan.Contains x) : 0 ≤ x :=
  (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans inside.1

/-- The lower bracket endpoint at the largest ordinate is safe across the entire original slab. -/
private theorem inner_height {y : Rational} (inSlab : span.Contains y) :
    fiber y saved.upper.interval.lower ≤ 1 / 2 :=
  (fiber_le_of_y_le _ inSlab.2).trans (saved.upper.lower_eq ▸ saved.upper.below)

/-- The upper bracket endpoint at the smallest ordinate is at least level across the whole slab. -/
private theorem outer_height {y : Rational} (inSlab : span.Contains y) :
    (1 / 2 : Rational) ≤ fiber y saved.lower.interval.upper :=
  (saved.lower.upper_eq ▸ saved.lower.above).trans (fiber_le_of_y_le _ inSlab.1)

/-- The conservative inner wall comes at or before the conservative outer wall. -/
public theorem walls_order : saved.upper.interval.lower ≤ saved.lower.interval.upper := by
  apply Arithmetic.le_of_not_gt_direct
  intro outside
  have outerNonnegative : 0 ≤ saved.lower.interval.upper :=
    inCrossing_nonnegative ⟨saved.refines.1.1.trans saved.lower.interval.valid, saved.refines.1.2⟩
  have rising := fiber_lt_of_x_lt (y := span.lower) saved.within.1 outerNonnegative outside
  have order := (saved.inner_height ⟨le_rfl, span.valid⟩).trans (saved.outer_height ⟨le_rfl, span.valid⟩)
  exact rising.2 order

/-- The closed inner strip is retained up to the certified inside wall. -/
@[expose] public def inner : Box :=
  ⟨0, saved.upper.interval.lower, span.lower, span.upper,
    inCrossing_nonnegative ⟨saved.refines.2.1, saved.upper.interval.valid.trans saved.refines.2.2⟩, span.valid⟩

/-- The closed outer strip includes every point before the certified outside wall. -/
public def outer : Box :=
  ⟨0, saved.lower.interval.upper, span.lower, span.upper,
    saved.inner.x_valid.trans saved.walls_order, span.valid⟩

/-- The shared enclosure between the inner and outer strips, with exact bracket walls. -/
@[expose] public def enclosure : Box :=
  ⟨saved.upper.interval.lower, saved.lower.interval.upper, span.lower, span.upper, saved.walls_order, span.valid⟩

/-- The same rational walls enclose the target on every original ordinate of this slab.

This sign pair uses the original height on that ordinate. It applies
whether or not the fiber contains an exact rational level point.
-/
public theorem wall_signs (y : Rational) (inside : span.Contains y) :
    fiber y saved.enclosure.xLower ≤ 1 / 2 ∧ (1 / 2 : Rational) ≤ fiber y saved.enclosure.xUpper :=
  ⟨saved.inner_height inside, saved.outer_height inside⟩

/-- The right side of the original counterclockwise strip uses the ascending ordinate clock. -/
private def rightSide (box : Box) : Edge :=
  ⟨0, 1, ⟨box.xUpper, box.yLower⟩, ⟨box.xUpper, box.yUpper⟩⟩

/-- The two enclosing sides use the same original bottom-to-top orientation. -/
public def sides : Edge × Edge := (rightSide saved.inner, rightSide saved.outer)

/-- Both directed side occurrences start at the lower original ordinate and finish at the upper. -/
public theorem sides_orientation :
    saved.sides.1.start = ⟨saved.enclosure.xLower, span.lower⟩ ∧
      saved.sides.1.finish = ⟨saved.enclosure.xLower, span.upper⟩ ∧
      saved.sides.2.start = ⟨saved.enclosure.xUpper, span.lower⟩ ∧
      saved.sides.2.finish = ⟨saved.enclosure.xUpper, span.upper⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every point in the inner strip lifts to the original height-trimmed polynomial graph. -/
public theorem inner_trimmed (point : Canonical) (inside : saved.inner.Contains point) :
    Trimmed (polynomialPosition height 2 ⟨point.re, point.im⟩) := by
  apply (trimmed_position _).mpr
  refine ⟨⟨inside.1, inside.2.1.trans (saved.upper.interval.valid.trans saved.refines.2.2),
    saved.within.1.trans inside.2.2.1, inside.2.2.2.trans saved.within.2⟩, ?_⟩
  exact (fiber_le_of_x_le (saved.within.1.trans inside.2.2.1) inside.1 inside.2.1).trans
    (saved.inner_height ⟨inside.2.2.1, inside.2.2.2⟩)

/-- Every original trimmed point at an ordinate of this slab lies in the outer strip. -/
public theorem trimmed_outer (point : Canonical) (yInside : span.Contains point.im)
    (trimmed : Trimmed (polynomialPosition height 2 ⟨point.re, point.im⟩)) : saved.outer.Contains point := by
  have original := (trimmed_position _).mp trimmed
  refine ⟨original.1.1, ?_, yInside.1, yInside.2⟩
  apply Arithmetic.le_of_not_gt_direct
  intro outside
  have rise := fiber_lt_of_x_lt (saved.within.1.trans yInside.1) saved.outer.x_valid outside
  exact rise.2 (original.2.trans (saved.outer_height yInside))

/-- Every unresolved point of the actual trim lies between the two original bracket walls. -/
public theorem unresolved_enclosed (point : Canonical) (yInside : span.Contains point.im)
    (trimmed : Trimmed (polynomialPosition height 2 ⟨point.re, point.im⟩))
    (notInner : ¬ saved.inner.Contains point) :
    saved.enclosure.Contains point := by
  have outer := saved.trimmed_outer point yInside trimmed
  refine ⟨?_, outer.2.1, yInside.1, yInside.2⟩
  apply Arithmetic.le_of_not_gt_direct
  intro before
  exact notInner ⟨outer.1, before.le, yInside.1, yInside.2⟩

/-- Every exact level point of the original graph lies inside the retained boundary enclosure. -/
public theorem level_enclosed (point : Canonical) (xNonnegative : 0 ≤ point.re)
    (yInside : span.Contains point.im) (meet : fiber point.im point.re = 1 / 2) :
    saved.enclosure.Contains point := by
  have yNonnegative : 0 ≤ point.im := saved.within.1.trans yInside.1
  refine ⟨?_, ?_, yInside.1, yInside.2⟩
  · apply Arithmetic.le_of_not_gt_direct
    intro before
    have rise := fiber_lt_of_x_lt yNonnegative xNonnegative before
    exact rise.2 ((saved.inner_height yInside).trans_eq meet.symm)
  · apply Arithmetic.le_of_not_gt_direct
    intro after
    have rise := fiber_lt_of_x_lt yNonnegative saved.outer.x_valid after
    exact rise.2 (meet.le.trans (saved.outer_height yInside))

/-- Above the half-unit crossing floor, an x displacement costs at least its length in height. -/
private theorem x_variation {y x z : Rational} (yNonnegative : 0 ≤ y)
    (xHalf : (1 / 2 : Rational) ≤ x) (ordered : x ≤ z) :
    z - x ≤ fiber y z - fiber y x := by
  have first : (1 : Rational) ≤ x + z :=
    (show (1 : Rational) = 1 / 2 + 1 / 2 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct xHalf (xHalf.trans ordered))
  have last : (1 : Rational) ≤ 1 + y :=
    (show (1 : Rational) = 0 + 1 by decide +kernel).trans_le
      ((Arithmetic.add_le_add_right_direct yNonnegative 1).trans_eq (by ring1))
  have factor := Arithmetic.mul_le_mul_direct first last (by decide +kernel)
    ((show (0 : Rational) ≤ 1 by decide +kernel).trans first)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct factor (Arithmetic.sub_nonneg_direct ordered)
  calc
    _ = (z - x) * (1 * 1) := by ring1
    _ ≤ (z - x) * ((x + z) * (1 + y)) := scaled
    _ = _ := by unfold fiber; ring1

/-- In the original unit parameter square, a y displacement costs at most its length in height. -/
private theorem y_variation {y z x : Rational} (inUnit : unit.Contains x) (ordered : y ≤ z) :
    fiber z x - fiber y x ≤ z - y := by
  have atMostOne : x ≤ 1 := inUnit.2
  have square : x * x ≤ 1 :=
    (Arithmetic.mul_le_mul_direct atMostOne atMostOne inUnit.1
      (show (0 : Rational) ≤ 1 by decide +kernel)).trans_eq (by decide +kernel)
  calc
    _ = (x * x) * (z - y) := by unfold fiber; ring1
    _ ≤ 1 * (z - y) := Arithmetic.mul_le_mul_of_nonneg_right_direct square (Arithmetic.sub_nonneg_direct ordered)
    _ = _ := by ring1

/-- The gap between the two inner-facing bracket endpoints is paid by the original slab height. -/
private theorem middle_gap : saved.lower.interval.lower - saved.upper.interval.upper ≤ span.width := by
  let l := saved.lower.interval.lower
  let u := saved.upper.interval.upper
  change l - u ≤ span.width
  rcases Basic.le_total l u with contained | separate
  · exact (Fraction.Order.Boundary.sub_nonpositive_iff.mpr contained).trans span.width_nonneg
  · have xHalf := saved.refines.2.1.trans saved.upper.interval.valid
    have xWithin : unit.Contains u := ⟨inCrossing_nonnegative ⟨xHalf, saved.refines.2.2⟩, saved.refines.2.2⟩
    have levels : fiber span.lower l ≤ fiber span.upper u :=
      (saved.lower.lower_eq ▸ saved.lower.below).trans (saved.upper.upper_eq ▸ saved.upper.above)
    calc
      _ ≤ fiber span.lower l - fiber span.lower u := x_variation saved.within.1 xHalf separate
      _ ≤ fiber span.upper u - fiber span.lower u :=
        Arithmetic.sub_le_sub_right_direct levels _
      _ ≤ span.width := y_variation xWithin span.valid

/-- The uncertainty width is at most two bracket widths plus the original ordinate width.

The original graph gains at least one height unit per x unit over the
crossing interval, and at most one height unit per y unit over the box.
-/
public theorem enclosure_width :
    saved.enclosure.widthX ≤ (1 / 2 : Rational) ^ depth + span.width := by
  have firstWidth : saved.lower.interval.width = (1 / 2 : Rational) ^ depth * (1 / 2) := by
    rw [saved.lower_eq]
    exact bracket_width _ _ _
  have lastWidth : saved.upper.interval.width = (1 / 2 : Rational) ^ depth * (1 / 2) := by
    rw [saved.upper_eq]
    exact bracket_width _ _ _
  calc
    _ = saved.lower.interval.width + (saved.lower.interval.lower - saved.upper.interval.upper) +
        saved.upper.interval.width := by
      dsimp only [enclosure, Box.widthX, Bounds.width]
      ring1
    _ ≤ saved.lower.interval.width + span.width + saved.upper.interval.width := by
      apply Arithmetic.add_le_add_right_direct
      exact Arithmetic.add_le_add_direct le_rfl saved.middle_gap
    _ = _ := by
      rw [firstWidth, lastWidth]
      calc
        _ = (1 / 2 + 1 / 2) * ((1 / 2 : Rational) ^ depth) + span.width := by ring1
        _ = _ := by rw [show (1 / 2 + 1 / 2 : Rational) = 1 by decide +kernel, one_mul]

/-- The uncertainty area is the bracket-wall width times the actual original ordinate width. -/
public theorem enclosure_area :
    Box.Content.boxContent saved.enclosure ≤ ((1 / 2 : Rational) ^ depth + span.width) * span.width := by
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct saved.enclosure_width span.width_nonneg
  exact weighted

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
