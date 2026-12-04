module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Read
public import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Bounded original two-equation crossings on implicit graph slices -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection
  (midpoint leftHalf rightHalf lower_le_midpoint midpoint_le_upper leftHalf_width rightHalf_width
    upper_sub_midpoint_eq_half_width midpoint_sub_lower_eq_half_width)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {fiber : Fiber box}
  {slice : Slice patch trim fiber} {domain : Bounds}

/-- The middle two quarters of the actual original transverse interval. -/
public def centralHalf (domain : Bounds) : Bounds :=
  ⟨midpoint (leftHalf domain), midpoint (rightHalf domain),
    (midpoint_le_upper (leftHalf domain)).trans (lower_le_midpoint (rightHalf domain))⟩

/-- The central half lies inside the actual original transverse interval. -/
public theorem centralHalf_refines (domain : Bounds) : (centralHalf domain).Refines domain :=
  ⟨lower_le_midpoint (leftHalf domain), midpoint_le_upper (rightHalf domain)⟩

/-- The left side distance of the central half is a quarter of the original width. -/
private theorem centralHalf_lowerGap (domain : Bounds) :
    midpoint domain - (centralHalf domain).lower = domain.width / 2 * (1 / 2) := by
  change (leftHalf domain).upper - midpoint (leftHalf domain) = _
  exact (upper_sub_midpoint_eq_half_width (leftHalf domain).lower (leftHalf domain).upper).trans
    (congrArg (· * (1 / 2 : Rational)) (leftHalf_width domain))

/-- The right side distance of the central half is the same quarter of the original width. -/
private theorem centralHalf_upperGap (domain : Bounds) :
    (centralHalf domain).upper - midpoint domain = domain.width / 2 * (1 / 2) := by
  change midpoint (rightHalf domain) - (rightHalf domain).lower = _
  exact (midpoint_sub_lower_eq_half_width (rightHalf domain).lower (rightHalf domain).upper).trans
    (congrArg (· * (1 / 2 : Rational)) (rightHalf_width domain))

/-- Both central quarters give the same half-width as ordinary bisection. -/
public theorem centralHalf_width (domain : Bounds) : (centralHalf domain).width = domain.width / 2 := by
  change (centralHalf domain).upper - (centralHalf domain).lower = _
  calc
    _ = ((centralHalf domain).upper - midpoint domain) + (midpoint domain - (centralHalf domain).lower) := by ring1
    _ = (domain.width / 2) * ((1 / 2 : Rational) + 1 / 2) := by
      rw [centralHalf_upperGap, centralHalf_lowerGap]
      ring1
    _ = _ := by rw [show (1 / 2 : Rational) + 1 / 2 = 1 by decide +kernel, Fraction.Field.mul_one_direct]

/-- A paid ambiguous midpoint already confines every original common root to the central half. -/
public theorem centralHalf_covers (middle : slice.Reading (midpoint domain)) {root : Fin 3 → Rational}
    (joint : slice.JointRoot root)
    (paid : middle.corrected.magnitude / slice.orientation.margin ≤ domain.width / 2 * (1 / 2)) :
    (centralHalf domain).Contains (root fiber.direction) := by
  have near := (middle.root_gap_le joint).trans paid
  constructor
  · apply Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ domain.width / 2 * (1 / 2) - -(root fiber.direction - midpoint domain) :=
        Arithmetic.sub_nonneg_direct ((Basic.le_max_right _ _).trans near)
      _ = _ := by rw [← centralHalf_lowerGap]; ring1
  · apply Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ domain.width / 2 * (1 / 2) - (root fiber.direction - midpoint domain) :=
        Arithmetic.sub_nonneg_direct ((Basic.le_max_left _ _).trans near)
      _ = _ := by rw [← centralHalf_upperGap]; ring1

set_option genInjectivity false in
/-- Oppositely signed original observations at the two transverse endpoints.

Both retain their own original height brackets, trim intervals and
residual payments. Each original common level point lies inside this
transverse enclosure.
-/
public structure TransverseBracket (slice : Slice patch trim fiber) (domain : Bounds) where
  /-- The retained lower endpoint is the original observation at the lower transverse clock. -/
  first : slice.Reading domain.lower
  /-- Its corrected original trim interval is strictly negative. -/
  negative : first.corrected.upper < 0
  /-- The retained upper endpoint is the original observation at the upper transverse clock. -/
  last : slice.Reading domain.upper
  /-- Its corrected original trim interval is strictly positive. -/
  positive : 0 < last.corrected.lower

namespace TransverseBracket

/-- Both original sign observations bound every original common root on the same slice. -/
public theorem covers (saved : slice.TransverseBracket domain) {root : Fin 3 → Rational}
    (joint : slice.JointRoot root) : domain.Contains (root fiber.direction) :=
  ⟨saved.first.root_after joint saved.negative, saved.last.root_before joint saved.positive⟩

/-- The original transverse span lies in the chart since both of its clocks do. -/
public theorem in_axis (saved : slice.TransverseBracket domain) : domain.Refines (box.axis fiber.direction) :=
  ⟨saved.first.inside.1, saved.last.inside.2⟩

end TransverseBracket

set_option genInjectivity false in
/-- A finite test of the two original slice endpoints, stopping at the first unresolved sign. -/
public inductive Endpoints (slice : Slice patch trim fiber) (domain : Bounds) where
  /-- The original lower observation did not certify the negative sign. -/
  | lower (reading : slice.Reading domain.lower) (unpaid : ¬ reading.corrected.upper < 0)
  /-- The original upper observation did not certify the positive sign. -/
  | upper (first : slice.Reading domain.lower) (negative : first.corrected.upper < 0)
      (last : slice.Reading domain.upper) (unpaid : ¬ 0 < last.corrected.lower)
  /-- Both original sign observations are retained. -/
  | certified (saved : slice.TransverseBracket domain)

/-- Check both original ends at the supplied finite height depth. -/
public def inspectEndpoints (slice : Slice patch trim fiber) (domain : Bounds)
    (inside : domain.Refines (box.axis fiber.direction)) (depth : Nat) : slice.Endpoints domain :=
  let first := slice.read domain.lower ⟨inside.1, domain.valid.trans inside.2⟩ depth
  if negative : first.corrected.upper < 0 then
    let last := slice.read domain.upper ⟨inside.1.trans domain.valid, inside.2⟩ depth
    if positive : 0 < last.corrected.lower then .certified ⟨first, negative, last, positive⟩
    else .upper first negative last positive
  else .lower first negative

/-- Confirm that the original endpoint test stopped at one of its two signs. -/
@[expose] public def Endpoints.Blocked : slice.Endpoints domain → Prop
  | .lower _ _ => True
  | .upper _ _ _ _ => True
  | .certified _ => False

set_option genInjectivity false in
/-- A single transverse refinement either halves the span or retains its first unresolved original test. -/
public inductive Step (slice : Slice patch trim fiber) (domain : Bounds) where
  /-- Both endpoints of the half-width original enclosure carry their actual signed observations. -/
  | advanced (next : Bounds) (nested : next.Refines domain) (half : next.width = domain.width / 2)
      (saved : slice.TransverseBracket next)
  /-- The ambiguous midpoint's original residual allowance exceeds the available center half. -/
  | midpointWide (middle : slice.Reading (midpoint domain)) (ambiguous : middle.corrected.Contains 0)
      (unpaid : ¬ middle.corrected.magnitude / slice.orientation.margin ≤ domain.width / 2 * (1 / 2))
  /-- The central half covers any common root but its first unpaid endpoint stopped the step. -/
  | centralSigns (middle : slice.Reading (midpoint domain)) (ambiguous : middle.corrected.Contains 0)
      (paid : middle.corrected.magnitude / slice.orientation.margin ≤ domain.width / 2 * (1 / 2))
      (attempt : slice.Endpoints (centralHalf domain)) (blocked : attempt.Blocked)

/-- A transverse step has a retained stopping reason. -/
@[expose] public def Step.Blocked : slice.Step domain → Prop
  | .advanced _ _ _ _ => False
  | .midpointWide _ _ _ => True
  | .centralSigns _ _ _ _ _ => True

/-- Use a strict original midpoint sign or pay its ambiguity and check the original central half.

Existing endpoint readings are reused in the ordinary half cases. In
the ambiguous case the same retained residual and slope floor pay the
central interval, and both of its own endpoint signs are checked.
-/
public def TransverseBracket.step (saved : slice.TransverseBracket domain) (heightDepth : Nat) :
    slice.Step domain :=
  let middle := slice.read (midpoint domain)
    ⟨saved.first.inside.1.trans (lower_le_midpoint domain),
      (midpoint_le_upper domain).trans saved.last.inside.2⟩ heightDepth
  match StrictSign.check middle.corrected with
  | .signed (.positive positive) =>
    .advanced (leftHalf domain) ⟨Basic.le_refl _, midpoint_le_upper domain⟩ (leftHalf_width domain)
      ⟨saved.first, saved.negative, middle, positive⟩
  | .signed (.negative negative) =>
    .advanced (rightHalf domain) ⟨lower_le_midpoint domain, Basic.le_refl _⟩ (rightHalf_width domain)
      ⟨middle, negative, saved.last, saved.positive⟩
  | .possible ambiguous =>
    if paid : middle.corrected.magnitude / slice.orientation.margin ≤ domain.width / 2 * (1 / 2) then
      let subspan := centralHalf domain
      let nested := centralHalf_refines domain
      match slice.inspectEndpoints subspan
        ⟨saved.in_axis.1.trans nested.1, nested.2.trans saved.in_axis.2⟩ heightDepth with
      | .certified next => .advanced subspan nested (centralHalf_width domain) next
      | .lower reading unpaid =>
        .centralSigns middle ambiguous paid (.lower reading unpaid) True.intro
      | .upper lower negative upper unpaid =>
        .centralSigns middle ambiguous paid (.upper lower negative upper unpaid) True.intro
    else .midpointWide middle ambiguous paid

set_option genInjectivity false in
/-- A bounded refinement of the initial transverse crossing span.

A stopped run retains the last bracket with both original endpoint
signs, unused budget, and its actual first unresolved step.
-/
public inductive Refinement (slice : Slice patch trim fiber) (original : Bounds) (fuel : Nat) where
  /-- The fixed budget was spent on successive half-width enclosures. -/
  | finished (domain : Bounds) (nested : domain.Refines original) (saved : slice.TransverseBracket domain)
  /-- The first unresolved step retains its original observations and unused budget. -/
  | stopped (domain : Bounds) (nested : domain.Refines original) (saved : slice.TransverseBracket domain)
      (remaining : Nat) (positive : 0 < remaining) (available : remaining ≤ fuel)
      (step : slice.Step domain) (blocked : step.Blocked)

/-- Spend a finite transverse budget, retaining the first unresolved original observation. -/
public def TransverseBracket.refine (heightDepth : Nat) :
    (fuel : Nat) → {domain : Bounds} → slice.TransverseBracket domain → slice.Refinement domain fuel
  | 0, domain, saved => .finished domain ⟨Basic.le_refl _, Basic.le_refl _⟩ saved
  | fuel + 1, domain, saved =>
    match saved.step heightDepth with
    | .advanced _ inside _ next =>
      match refine heightDepth fuel next with
      | .finished target nested result =>
        .finished target ⟨inside.1.trans nested.1, nested.2.trans inside.2⟩ result
      | .stopped target nested result remaining positive available failure blocked =>
        .stopped target ⟨inside.1.trans nested.1, nested.2.trans inside.2⟩ result remaining positive
          (available.trans (Nat.le_succ _)) failure blocked
    | .midpointWide middle ambiguous unpaid =>
      .stopped domain ⟨Basic.le_refl _, Basic.le_refl _⟩ saved (fuel + 1) (Nat.zero_lt_succ _) (Nat.le_refl _)
        (.midpointWide middle ambiguous unpaid) True.intro
    | .centralSigns middle ambiguous paid attempt failed =>
      .stopped domain ⟨Basic.le_refl _, Basic.le_refl _⟩ saved (fuel + 1) (Nat.zero_lt_succ _) (Nat.le_refl _)
        (.centralSigns middle ambiguous paid attempt failed) True.intro

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice
