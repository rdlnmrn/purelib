module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Truncation
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Cover
-- The actual cover retains the ordered list of slab enclosures.
-- The original horizontal walls are the endpoints of these retained brackets.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! # Original trim-mask changes on a rational sampling box -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition)

variable {depth : Nat} (saved : Slab unit depth)

/-- On a strictly positive horizontal coordinate the original height strictly increases with ordinate. -/
private theorem fiber_lt_of_y_lt {x y z : Rational} (positive : 0 < x) (rise : y < z) :
    fiber y x < fiber z x :=
  Arithmetic.mul_lt_mul_of_pos_left_direct (Arithmetic.mul_pos_direct positive positive)
    (Arithmetic.add_lt_add_left_direct rise 1)

/-- A change across the original height mask touches the actual retained uncertainty cover.

The lower-left and upper-right tags bracket the height. A contact on the
right vertical reads its rational ordinate exactly. A contact along the
bottom horizontal instead uses the closed rational bracket walls at that
same actual ordinate, even when the meet has no rational position.
-/
public theorem levelBox_contact (verticalDepth : Nat) {leaf : Box} (within : leaf.Refines Box.unit)
    {first last : Canonical} (firstInside : leaf.Contains first) (lastInside : leaf.Contains last)
    (firstHeight : fiber first.im first.re ≤ 1 / 2) (lastHeight : (1 / 2 : Rational) < fiber last.im last.re) :
    ∃ candidate ∈ saved.enclosures verticalDepth, ∃ tag, leaf.Contains tag ∧ candidate.Contains tag := by
  have lowHeight : fiber leaf.yLower leaf.xLower ≤ 1 / 2 :=
    (fiber_le_of_x_le within.2.2.1 within.1 firstInside.1).trans
      ((fiber_le_of_y_le first.re firstInside.2.2.1).trans firstHeight)
  have highHeight : (1 / 2 : Rational) < fiber leaf.yUpper leaf.xUpper :=
    lastHeight.trans_le ((fiber_le_of_y_le last.re lastInside.2.2.2).trans
      (fiber_le_of_x_le (within.2.2.1.trans leaf.y_valid) (within.1.trans lastInside.1) lastInside.2.1))
  by_cases atRight : fiber leaf.yLower leaf.xUpper ≤ 1 / 2
  · have positive : 0 < leaf.xUpper := by
      refine ⟨within.1.trans leaf.x_valid, fun nonpositive => ?_⟩
      have zero := Basic.le_antisymm _ _ nonpositive (within.1.trans leaf.x_valid)
      rw [zero] at highHeight
      have impossible : fiber leaf.yUpper 0 = 0 := by unfold fiber; ring1
      exact (impossible ▸ highHeight).not_ge (by decide +kernel)
    let tag : Canonical := ⟨leaf.xUpper, (levelPoint leaf.xUpper).y⟩
    have exactLevel := levelPoint_height positive
    have lower : leaf.yLower ≤ tag.im := by
      apply Arithmetic.le_of_not_gt_direct
      intro earlier
      exact ((fiber_lt_of_y_lt positive earlier).trans_le atRight).ne exactLevel
    have upper : tag.im ≤ leaf.yUpper := by
      apply Arithmetic.le_of_not_gt_direct
      intro later
      exact highHeight.not_ge ((fiber_le_of_y_le leaf.xUpper later.le).trans_eq exactLevel)
    have tagInside : leaf.Contains tag := ⟨leaf.x_valid, le_rfl, lower, upper⟩
    have contained := within.contains tagInside
    obtain ⟨candidate, member, actual⟩ := saved.level_covered verticalDepth tag contained.1
      ⟨contained.2.2.1, contained.2.2.2⟩ exactLevel
    exact ⟨candidate, member, tag, tagInside, actual⟩
  · have ordinate : unit.Contains leaf.yLower := ⟨within.2.2.1, leaf.y_valid.trans within.2.2.2⟩
    obtain ⟨entry, member, across⟩ := saved.parts_cover verticalDepth ordinate
    let box := entry.2.enclosure
    have signs := entry.2.wall_signs leaf.yLower across
    have opening : box.xLower ≤ leaf.xUpper := by
      apply Arithmetic.le_of_not_gt_direct
      intro after
      exact atRight ((fiber_le_of_x_le within.2.2.1 (within.1.trans leaf.x_valid) after.le).trans signs.1)
    have boxUpper : 0 ≤ box.xUpper := (by decide +kernel : (0 : Rational) ≤ 1 / 2).trans
      (entry.2.refines.1.1.trans entry.2.lower.interval.valid)
    have closing : leaf.xLower ≤ box.xUpper := by
      apply Arithmetic.le_of_not_gt_direct
      intro before
      exact ((fiber_lt_of_x_lt within.2.2.1 boxUpper before).trans_le lowHeight).not_ge signs.2
    let tag : Canonical := ⟨max leaf.xLower box.xLower, leaf.yLower⟩
    refine ⟨box, ?_, tag, ?_, ?_⟩
    · unfold enclosures
      exact Purelib.Data.List.Map.mem_map.mpr ⟨entry, member, rfl⟩
    · exact ⟨Basic.le_max_left _ _, Basic.max_le leaf.x_valid opening, le_rfl, leaf.y_valid⟩
    · exact ⟨Basic.le_max_right _ _, Basic.max_le closing box.x_valid, across.1, across.2⟩

/-- The exact line at the temporary cap, extended over the unit ordinate interval for a cover payment. -/
@[expose] public def capContactBox : Box :=
  ⟨saved.lower.interval.lower, saved.lower.interval.lower, 0, 1, le_rfl, by decide +kernel⟩

/-- A change in the exact capped membership touches either the original height cover or the original cap line.

The two compared tags stay in their original rational box. The additional
cap line is only an allowance for the masked discontinuity; the paid
height-contact boxes are the same actual finite slab enclosures.
-/
public theorem truncationBox_contact (verticalDepth : Nat) {leaf : Box} (within : leaf.Refines Box.unit)
    {first last : Canonical} (firstInside : leaf.Contains first) (lastInside : leaf.Contains last)
    (active : saved.Truncated ⟨first.re, first.im⟩) (inactive : ¬ saved.Truncated ⟨last.re, last.im⟩) :
    ∃ candidate ∈ saved.capContactBox :: saved.enclosures verticalDepth,
      ∃ tag, leaf.Contains tag ∧ candidate.Contains tag := by
  let marker := saved.lower.interval.lower
  by_cases before : last.re ≤ marker
  · have firstHeight := ((trimmed_position _).mp active.1).2
    have lastHeight : (1 / 2 : Rational) < fiber last.im last.re :=
      Arithmetic.lt_of_not_ge_direct fun heightBound =>
        inactive ⟨(trimmed_position _).mpr ⟨within.contains lastInside, heightBound⟩, before⟩
    obtain ⟨candidate, member, tag, left, right⟩ :=
      saved.levelBox_contact verticalDepth within firstInside lastInside firstHeight lastHeight
    exact ⟨candidate, List.mem_cons_of_mem _ member, tag, left, right⟩
  · let tag : Canonical := ⟨marker, first.im⟩
    have lower := firstInside.1.trans active.2
    have upper := (Arithmetic.lt_of_not_ge_direct before).le.trans lastInside.2.1
    have ordinate := within.contains firstInside
    exact ⟨saved.capContactBox, List.mem_cons_self, tag,
      ⟨lower, upper, firstInside.2.2.1, firstInside.2.2.2⟩,
      ⟨le_rfl, le_rfl, ordinate.2.2.1, ordinate.2.2.2⟩⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
