module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Quadrilateral.Trace.Crossing
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite contact strips and original ports of two crossing section traces -/

namespace Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.ConvexCombination (segmentParameter segmentParameter_bounds segmentParameter_interpolates)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational (Box)

/-- The closed span of two original rational ordinates. -/
private def between (first last : Rational) : Bounds :=
  ⟨min first last, max first last,
    (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩

/-- The first original endpoint belongs to its closed ordinate span. -/
private theorem between_first (first last : Rational) : (between first last).Contains first :=
  ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩

/-- The second original endpoint belongs to its closed ordinate span. -/
private theorem between_last (first last : Rational) : (between first last).Contains last :=
  ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩

/-- With positive endpoint denominators, an arc stays between its original endpoint ordinates. -/
private theorem ordinate_between (trace : Trace) {span : Bounds} {first : Rational}
    (inside : span.Contains first) (lower : 0 < trace.vertical span.lower)
    (upper : 0 < trace.vertical span.upper) :
    (between (trace.ordinate span.lower) (trace.ordinate span.upper)).Contains (trace.ordinate first) := by
  have betweenParameters : min span.lower span.upper ≤ first ∧ first ≤ max span.lower span.upper :=
    ⟨(Basic.min_le_left _ _).trans inside.1, inside.2.trans (Basic.le_max_right _ _)⟩
  let t := segmentParameter span.lower span.upper first
  have inUnit := segmentParameter_bounds span.lower span.upper first betweenParameters
  have parameter : span.lower + t * (span.upper - span.lower) = first :=
    segmentParameter_interpolates span.lower span.upper first betweenParameters
  have readNumerator : -trace.offset span.lower + t * (-trace.offset span.upper - -trace.offset span.lower) =
      -trace.offset first := by rw [← parameter]; unfold offset; ring1
  have readDenominator : trace.vertical span.lower + t * (trace.vertical span.upper - trace.vertical span.lower) =
      trace.vertical first := by rw [← parameter]; unfold vertical; ring1
  have enclosed := Box.coordinate_ratio_between (parameter := t)
    (between_first (trace.ordinate span.lower) (trace.ordinate span.upper))
    (between_last (trace.ordinate span.lower) (trace.ordinate span.upper))
    (Arithmetic.mul_pos_direct lower upper) inUnit
  rw [readNumerator, readDenominator] at enclosed
  exact enclosed

variable {left right : Trace} {extent : Bounds}

set_option genInjectivity false in
/-- One finite piece of the original overlap, indexed by both exact arcs and their retained bracket depth.

The four ports are ordered along their own graph, at the original
lower and upper bracket edges. Their ordinate values are computed once.
-/
public structure Strip (crossing : Crossing left right extent) (depth : Nat) where
  /-- The original crossing bracket at this exact depth. -/
  bracket : Bracket (left.difference right) 0
  /-- Readback to the supplied crossing and its actual finite refinement. -/
  bracket_eq : bracket = crossing.contactBand depth
  /-- The lower and upper port ordinate of the original left arc. -/
  leftPorts : Rational × Rational
  /-- The lower and upper port ordinate of the original right arc. -/
  rightPorts : Rational × Rational
  /-- Each left port remains on the same left arc at its own original bracket edge. -/
  left_read : leftPorts.1 = left.ordinate bracket.interval.lower ∧
    leftPorts.2 = left.ordinate bracket.interval.upper
  /-- Each right port remains on the same right arc at its own original bracket edge. -/
  right_read : rightPorts.1 = right.ordinate bracket.interval.lower ∧
    rightPorts.2 = right.ordinate bracket.interval.upper

namespace Strip

variable {crossing : Crossing left right extent} {depth : Nat}

/-- Read exactly the four original graph ports at the two sides of the requested retained bracket. -/
public def atDepth (crossing : Crossing left right extent) (depth : Nat) : Strip crossing depth :=
  let saved := crossing.contactBand depth
  let low := saved.interval.lower
  let high := saved.interval.upper
  ⟨saved, rfl, (left.ordinate low, left.ordinate high), (right.ordinate low, right.ordinate high),
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The same retained horizontal cut may be read on either original side of the strip. -/
public def cut (strip : Strip crossing depth) (upper : Bool) : Rational :=
  if upper then strip.bracket.interval.upper else strip.bracket.interval.lower

/-- Read a labelled endpoint on the original left arc, from entry to exit. -/
public def leftPort (strip : Strip crossing depth) (upper : Bool) : Canonical :=
  ⟨strip.cut upper, if upper then strip.leftPorts.2 else strip.leftPorts.1⟩

/-- Read a labelled endpoint on the original right arc, from entry to exit. -/
public def rightPort (strip : Strip crossing depth) (upper : Bool) : Canonical :=
  ⟨strip.cut upper, if upper then strip.rightPorts.2 else strip.rightPorts.1⟩

/-- The left port reads the original sampled trace on the same side used by the neighboring strip. -/
public theorem leftPort_eq (strip : Strip crossing depth) (upper : Bool) :
    strip.leftPort upper = ⟨strip.cut upper, left.ordinate (strip.cut upper)⟩ := by
  cases upper
  · exact congrArg (fun height => (⟨strip.cut false, height⟩ : Canonical)) strip.left_read.1
  · exact congrArg (fun height => (⟨strip.cut true, height⟩ : Canonical)) strip.left_read.2

/-- The right port reads the original sampled trace on the same side used by the neighboring strip. -/
public theorem rightPort_eq (strip : Strip crossing depth) (upper : Bool) :
    strip.rightPort upper = ⟨strip.cut upper, right.ordinate (strip.cut upper)⟩ := by
  cases upper
  · exact congrArg (fun height => (⟨strip.cut false, height⟩ : Canonical)) strip.right_read.1
  · exact congrArg (fun height => (⟨strip.cut true, height⟩ : Canonical)) strip.right_read.2

/-- The retained first-coordinate interval lies in the original overlap extent. -/
public theorem within (strip : Strip crossing depth) : strip.bracket.interval.Refines extent := by
  rw [strip.bracket_eq]
  exact crossing.contactBand_within depth

/-- Either ambient cut parameter still belongs to the same original overlap extent. -/
public theorem cut_inside (strip : Strip crossing depth) (upper : Bool) : extent.Contains (strip.cut upper) := by
  cases upper
  · exact ⟨strip.within.1, strip.bracket.interval.valid.trans strip.within.2⟩
  · exact ⟨strip.within.1.trans strip.bracket.interval.valid, strip.within.2⟩

/-- The closed parameter part before the retained contact strip, with its original entry port. -/
public def before (strip : Strip crossing depth) : Bounds :=
  ⟨extent.lower, strip.bracket.interval.lower, strip.within.1⟩

/-- The closed parameter part after the retained contact strip, with its original exit port. -/
public def after (strip : Strip crossing depth) : Bounds :=
  ⟨strip.bracket.interval.upper, extent.upper, strip.within.2⟩

set_option genInjectivity false in
/-- Identify the retained cut piece for an original horizontal parameter. -/
public inductive Piece (strip : Strip crossing depth) (parameter : Rational) where
  /-- The parameter is on the original left-arc side before the contact band. -/
  | before (inside : strip.before.Contains parameter)
  /-- The contact band retains both original arcs. -/
  | contact (inside : strip.bracket.interval.Contains parameter)
  /-- The parameter is on the original right-arc side after the contact band. -/
  | after (inside : strip.after.Contains parameter)

/-- Locate the exact finite piece, choosing the exterior arc at either original port edge. -/
public def locate (strip : Strip crossing depth) (parameter : Rational) (inside : extent.Contains parameter) :
    strip.Piece parameter :=
  if before : parameter ≤ strip.bracket.interval.lower then .before ⟨inside.1, before⟩
  else if after : strip.bracket.interval.upper ≤ parameter then .after ⟨after, inside.2⟩
  else .contact ⟨(Arithmetic.lt_of_not_ge_direct before).le, (Arithmetic.lt_of_not_ge_direct after).le⟩

/-- The three finite cuts cover exactly the original overlap extent. -/
public theorem cover (strip : Strip crossing depth) (parameter : Rational) :
    extent.Contains parameter ↔ strip.before.Contains parameter ∨
      strip.bracket.interval.Contains parameter ∨ strip.after.Contains parameter := by
  constructor
  · intro inside
    cases strip.locate parameter inside with
    | before found => exact .inl found
    | contact found => exact .inr (.inl found)
    | after found => exact .inr (.inr found)
  · intro located
    rcases located with before | middle | after
    · exact ⟨before.1, before.2.trans (strip.bracket.interval.valid.trans strip.within.2)⟩
    · exact ⟨strip.within.1.trans middle.1, middle.2.trans strip.within.2⟩
    · exact ⟨strip.within.1.trans (strip.bracket.interval.valid.trans after.1), after.2⟩

/-- The original right arc is weakly below at the entry and weakly above at the exit.

An exact rational contact at one cut may tie its two ports without
identifying the original arcs or changing their direction.
-/
public theorem portOrder (strip : Strip crossing depth) :
    strip.rightPorts.1 ≤ strip.leftPorts.1 ∧ strip.leftPorts.2 ≤ strip.rightPorts.2 := by
  let span := strip.bracket.interval
  have low := crossing.vertical_pos ⟨strip.within.1, span.valid.trans strip.within.2⟩
  have high := crossing.vertical_pos ⟨strip.within.1.trans span.valid, strip.within.2⟩
  have below : left.difference right span.lower ≤ 0 := strip.bracket.lower_eq ▸ strip.bracket.below
  have above : 0 ≤ left.difference right span.upper := strip.bracket.upper_eq ▸ strip.bracket.above
  rw [difference_eq_scaled left right span.lower low.1.ne' low.2.ne'] at below
  rw [difference_eq_scaled left right span.upper high.1.ne' high.2.ne'] at above
  rw [strip.left_read.1, strip.left_read.2, strip.right_read.1, strip.right_read.2]
  rw [← zero_mul (left.vertical span.lower * right.vertical span.lower)] at below
  rw [← zero_mul (left.vertical span.upper * right.vertical span.upper)] at above
  exact ⟨Boundary.sub_nonpositive_iff.mp
      (Arithmetic.le_of_mul_le_mul_right_direct below (Arithmetic.mul_pos_direct low.1 low.2)),
    Arithmetic.le_of_sub_nonneg_direct
      (Arithmetic.le_of_mul_le_mul_right_direct above (Arithmetic.mul_pos_direct high.1 high.2))⟩

/-- Nonzero retained endpoint differences give distinct ports in their exact entry and exit orders. -/
public theorem portOrder_strict (strip : Strip crossing depth)
    (entry : left.difference right (strip.cut false) ≠ 0)
    (exit : left.difference right (strip.cut true) ≠ 0) :
    strip.rightPorts.1 < strip.leftPorts.1 ∧ strip.leftPorts.2 < strip.rightPorts.2 := by
  have distinct (upper : Bool) (nonzero : left.difference right (strip.cut upper) ≠ 0) :
      right.ordinate (strip.cut upper) ≠ left.ordinate (strip.cut upper) := by
    intro same
    have positive := crossing.vertical_pos (strip.cut_inside upper)
    apply nonzero
    rw [difference_eq_scaled left right _ positive.1.ne' positive.2.ne', same, sub_self, zero_mul]
  refine ⟨⟨strip.portOrder.1, fun backward => ?_⟩, ⟨strip.portOrder.2, fun backward => ?_⟩⟩
  · apply distinct false entry
    exact strip.right_read.1.symm.trans
      ((Basic.le_antisymm _ _ strip.portOrder.1 backward).trans strip.left_read.1)
  · apply distinct true exit
    exact strip.right_read.2.symm.trans
      ((Basic.le_antisymm _ _ backward strip.portOrder.2).trans strip.left_read.2)

/-- The retained ordering selects the true upper arc on each closed exterior piece. -/
public theorem before_read (strip : Strip crossing depth) {parameter : Rational}
    (inside : strip.before.Contains parameter) :
    max (left.ordinate parameter) (right.ordinate parameter) = left.ordinate parameter := by
  by_cases same : parameter = strip.bracket.interval.lower
  · rw [same]
    exact Basic.max_eq_left ((strip.right_read.1.symm.trans_le strip.portOrder.1).trans_eq strip.left_read.1)
  · have strict : parameter < (crossing.contactBand depth).interval.lower := by
      rw [← strip.bracket_eq]
      exact ⟨inside.2, fun backward => same (Basic.le_antisymm _ _ inside.2 backward)⟩
    exact Basic.max_eq_left (crossing.right_below depth
      ⟨inside.1, inside.2.trans (strip.bracket.interval.valid.trans strip.within.2)⟩ strict).le

/-- The retained ordering selects the true upper arc on the closed piece after contact. -/
public theorem after_read (strip : Strip crossing depth) {parameter : Rational}
    (inside : strip.after.Contains parameter) :
    max (left.ordinate parameter) (right.ordinate parameter) = right.ordinate parameter := by
  by_cases same : parameter = strip.bracket.interval.upper
  · rw [same]
    exact Basic.max_eq_right ((strip.left_read.2.symm.trans_le strip.portOrder.2).trans_eq strip.right_read.2)
  · have strict : (crossing.contactBand depth).interval.upper < parameter := by
      rw [← strip.bracket_eq]
      exact ⟨inside.1, fun backward => same (Basic.le_antisymm _ _ backward inside.1)⟩
    exact Basic.max_eq_right (crossing.left_below depth
      ⟨strip.within.1.trans (strip.bracket.interval.valid.trans inside.1), inside.2⟩ strict).le

/-- The closed ordinate span between the two cached original left-arc ports. -/
public def leftSpan (strip : Strip crossing depth) : Bounds :=
  between strip.leftPorts.1 strip.leftPorts.2

/-- The closed ordinate span between the two cached original right-arc ports. -/
public def rightSpan (strip : Strip crossing depth) : Bounds :=
  between strip.rightPorts.1 strip.rightPorts.2

/-- The common ordinate span contains both original arc fragments. -/
public def height (strip : Strip crossing depth) : Bounds :=
  Interval.Arithmetic.hull strip.leftSpan strip.rightSpan

/-- The actual contact rectangle uses the retained horizontal cut and the common original port hull. -/
public def rectangle (strip : Strip crossing depth) : Box :=
  ⟨strip.cut false, strip.cut true, strip.height.lower, strip.height.upper,
    strip.bracket.interval.valid, strip.height.valid⟩

/-- Every between-arc point in the retained horizontal band belongs to the finite rectangular cover. -/
public theorem ribbon_inside (strip : Strip crossing depth) (point : Canonical)
    (inside : strip.bracket.interval.Contains point.re)
    (betweenArcs : min (left.ordinate point.re) (right.ordinate point.re) ≤ point.im ∧
      point.im ≤ max (left.ordinate point.re) (right.ordinate point.re)) :
    strip.rectangle.Contains point := by
  let span := strip.bracket.interval
  have lower := crossing.vertical_pos ⟨strip.within.1, span.valid.trans strip.within.2⟩
  have upper := crossing.vertical_pos ⟨strip.within.1.trans span.valid, strip.within.2⟩
  have inLeft : strip.leftSpan.Contains (left.ordinate point.re) := by
    unfold leftSpan
    rw [strip.left_read.1, strip.left_read.2]
    exact ordinate_between left inside lower.1 upper.1
  have inRight : strip.rightSpan.Contains (right.ordinate point.re) := by
    unfold rightSpan
    rw [strip.right_read.1, strip.right_read.2]
    exact ordinate_between right inside lower.2 upper.2
  have leftHull := Interval.Arithmetic.hull_contains_left strip.leftSpan strip.rightSpan inLeft
  have rightHull := Interval.Arithmetic.hull_contains_right strip.leftSpan strip.rightSpan inRight
  exact ⟨inside.1, inside.2, (Basic.le_min leftHull.1 rightHull.1).trans betweenArcs.1,
    betweenArcs.2.trans (Basic.max_le leftHull.2 rightHull.2)⟩

/-- The exact left port lies on its original trace. -/
public theorem leftPort_zero (strip : Strip crossing depth) (upper : Bool) :
    left.level (strip.leftPort upper).re (strip.leftPort upper).im = 0 := by
  rw [strip.leftPort_eq]
  exact left.level_ordinate _ (crossing.vertical_pos (strip.cut_inside upper)).1.ne'

/-- The exact right port lies on its original trace. -/
public theorem rightPort_zero (strip : Strip crossing depth) (upper : Bool) :
    right.level (strip.rightPort upper).re (strip.rightPort upper).im = 0 := by
  rw [strip.rightPort_eq]
  exact right.level_ordinate _ (crossing.vertical_pos (strip.cut_inside upper)).2.ne'

/-- The finite ribbon cover pays exactly its original horizontal width times its port-hull height. -/
public theorem rectangle_area (strip : Strip crossing depth) :
    Box.Content.boxContent strip.rectangle = strip.bracket.interval.width * strip.height.width := (rfl)

/-- Overlapping ordinate spans bound their common hull by the sum of their two original heights. -/
private theorem width_hull_le {first last : Bounds} (firstLe : first.lower ≤ last.upper)
    (lastLe : last.lower ≤ first.upper) :
    (Interval.Arithmetic.hull first last).width ≤ first.width + last.width := by
  let total := first.width + last.width
  have rightOverFirst : last.upper ≤ first.lower + total := calc
    _ = last.lower + last.width := by unfold Bounds.width; ring1
    _ ≤ first.upper + last.width := Arithmetic.add_le_add_right_direct lastLe _
    _ = _ := by unfold total Bounds.width; ring1
  have leftOverLast : first.upper ≤ last.lower + total := calc
    _ = first.lower + first.width := by unfold Bounds.width; ring1
    _ ≤ last.upper + first.width := Arithmetic.add_le_add_right_direct firstLe _
    _ = _ := by unfold total Bounds.width; ring1
  have leftOverFirst : first.upper ≤ first.lower + total := calc
    _ = first.lower + first.width + 0 := by unfold Bounds.width; ring1
    _ ≤ first.lower + first.width + last.width := Arithmetic.add_le_add_direct (Basic.le_refl _) last.width_nonneg
    _ = _ := by unfold total; ring1
  have rightOverLast : last.upper ≤ last.lower + total := calc
    _ = last.lower + last.width + 0 := by unfold Bounds.width; ring1
    _ ≤ last.lower + last.width + first.width := Arithmetic.add_le_add_direct (Basic.le_refl _) first.width_nonneg
    _ = _ := by unfold total; ring1
  change max first.upper last.upper - min first.lower last.lower ≤ total
  by_cases firstBelow : first.lower ≤ last.lower
  · rw [Basic.min_eq_left firstBelow]
    exact (Arithmetic.sub_le_sub_right_direct (Basic.max_le leftOverFirst rightOverFirst) _).trans_eq (by ring1)
  · rw [Basic.min_eq_right (Arithmetic.lt_of_not_ge_direct firstBelow).le]
    exact (Arithmetic.sub_le_sub_right_direct (Basic.max_le leftOverLast rightOverLast) _).trans_eq (by ring1)

/-- The exact contact rectangle's area is at most the horizontal width times both original arc variations.

The two endpoint orders guarantee overlapping ordinate spans, even
when the actual intersection does not have rational coordinates.
-/
public theorem rectangle_area_le (strip : Strip crossing depth) :
    Box.Content.boxContent strip.rectangle ≤
      strip.bracket.interval.width * (strip.leftSpan.width + strip.rightSpan.width) := by
  have low := (between_first strip.rightPorts.1 strip.rightPorts.2).1.trans
    (strip.portOrder.1.trans (between_first strip.leftPorts.1 strip.leftPorts.2).2)
  have high := (between_last strip.leftPorts.1 strip.leftPorts.2).1.trans
    (strip.portOrder.2.trans (between_last strip.rightPorts.1 strip.rightPorts.2).2)
  rw [strip.rectangle_area]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (width_hull_le high low) strip.bracket.interval.width_nonneg

end Strip

end Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing
