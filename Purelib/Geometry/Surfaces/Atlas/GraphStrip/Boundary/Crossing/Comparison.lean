module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
public import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Independent sign brackets for one strictly ordered original crossing -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {extent : Bounds} {first second : RationalFunction 2}

private theorem lower_le_other_upper (left right : UpperCrossing extent first second)
    (leftDepth rightDepth : Nat) :
    (left.bracket leftDepth).interval.lower ≤ (right.bracket rightDepth).interval.upper := by
  apply Arithmetic.le_of_not_gt_direct
  intro separated
  let before := right.bracket rightDepth
  let after := left.bracket leftDepth
  have beforeIn := right.bracket_inside rightDepth
  have afterIn := left.bracket_inside leftDepth
  have strict := left.increasing before.interval.upper after.interval.lower
    ⟨beforeIn.1.trans before.interval.valid, beforeIn.2⟩
    ⟨afterIn.1, after.interval.valid.trans afterIn.2⟩ separated
  have low := after.below
  have high := before.above
  rw [after.lower_eq] at low
  rw [before.upper_eq] at high
  exact (high.trans_lt strict).2 low

/-- Two certified brackets of the same increasing height difference overlap at every retained depth.

Both brackets use the same original functions and horizontal extent.
The endpoint signs and strict increase exclude separation in either
order, without selecting an exact root.
-/
public theorem brackets_overlap (left right : UpperCrossing extent first second) (leftDepth rightDepth : Nat) :
    (left.bracket leftDepth).interval.lower ≤ (right.bracket rightDepth).interval.upper ∧
      (right.bracket rightDepth).interval.lower ≤ (left.bracket leftDepth).interval.upper :=
  ⟨lower_le_other_upper left right leftDepth rightDepth, lower_le_other_upper right left rightDepth leftDepth⟩

namespace Cut

variable {before after : UpperCrossing extent first second}

/-- The exact horizontal clock span between the two original retained candidate markers. -/
@[expose] public def markerSpan (left : Cut before) (right : Cut after) : Bounds :=
  Interval.Arithmetic.hull (Interval.Arithmetic.constant left.marker) (Interval.Arithmetic.constant right.marker)

/-- Both independently retained markers bound an original segment inside the common horizontal extent. -/
public theorem markerSpan_inside (left : Cut before) (right : Cut after) :
    (left.markerSpan right).Refines extent :=
  ⟨Basic.le_min left.marker_inside.1 right.marker_inside.1, Basic.max_le left.marker_inside.2 right.marker_inside.2⟩

/-- The marker span's width is exactly the absolute difference of the original switch candidates. -/
public theorem markerSpan_width (left : Cut before) (right : Cut after) :
    (left.markerSpan right).width = Fraction.abs (left.marker - right.marker) := by
  change max left.marker right.marker - min left.marker right.marker = _
  rcases Basic.le_total left.marker right.marker with ordered | ordered
  · rw [Basic.max_eq_right ordered, Basic.min_eq_left ordered, abs_sub_comm_direct,
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered)]
  · rw [Basic.max_eq_left ordered, Basic.min_eq_right ordered,
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered)]

/-- Two independently chosen marker coordinates differ by at most the sum of their own overlapping bracket widths. -/
public theorem markers_sub_le (left : Cut before) (right : Cut after) :
    Fraction.abs (left.marker - right.marker) ≤
      (before.bracket left.depth).interval.width + (after.bracket right.depth).interval.width := by
  let a := (before.bracket left.depth).interval
  let b := (after.bracket right.depth).interval
  have overlap := before.brackets_overlap after left.depth right.depth
  change max (left.marker - right.marker) (-(left.marker - right.marker)) ≤ a.width + b.width
  have against (first last : Bounds) (joined : first.lower ≤ last.upper) :
      first.upper - last.lower ≤ first.width + last.width := by
    have budget := Arithmetic.add_le_add_direct (Basic.le_refl (first.upper - last.lower))
      (Arithmetic.sub_nonneg_direct joined)
    exact (show first.upper - last.lower = (first.upper - last.lower) + 0 by ring1).trans_le
      (budget.trans_eq (by dsimp only [Bounds.width]; ring1))
  apply Basic.max_le
  · exact (Arithmetic.sub_le_sub_direct left.inside.2 right.inside.1).trans (against a b overlap.1)
  · rw [show -(left.marker - right.marker) = right.marker - left.marker by ring1]
    exact (Arithmetic.sub_le_sub_direct right.inside.2 left.inside.1).trans
      ((against b a overlap.2).trans_eq (Fraction.Field.add_comm _ _))

end Cut

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
