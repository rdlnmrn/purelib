module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact
import Purelib.Tactic.Ring

/-! # Adjacent-face turns of the original polynomial level near an inside corner -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Surfaces.Implicit (StrictSign)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- An original directional interval giving the exact strict derivative sign on its box. -/
public structure TurnDirection (model : Sparse Rational 2) (box : Box) (axis : Axis) where
  /-- The already computed original ranges on the whole leaf. -/
  ranges : FiberRanges model box axis
  /-- True in the original positive coordinate direction. -/
  rising : Bool
  /-- Both differential and secant factors are positive in the retained orientation. -/
  regular : 0 < (orientedRange rising ranges.secants).lower

namespace TurnDirection

/-- Inspect the retained whole-box directional interval against zero. -/
public def inspect (model : Sparse Rational 2) (box : Box) (axis : Axis) :
    {ranges : FiberRanges model box axis // ranges.secants.Contains 0} ⊕ TurnDirection model box axis :=
  let originals := FiberRanges.ofBox model box axis
  match StrictSign.check originals.secants with
  | .possible unresolved => .inl ⟨originals, unresolved⟩
  | .signed (.positive positive) => .inr ⟨originals, true, positive⟩
  | .signed (.negative negative) =>
    .inr ⟨originals, false, (show (0 : Rational) = -0 by decide +kernel).trans_lt
      (Arithmetic.neg_lt_neg_direct negative)⟩

variable {model : Sparse Rational 2} {box : Box} {axis : Axis} (saved : TurnDirection model box axis)

/-- The original coordinate of the lower-valued perpendicular face. -/
@[expose] public def near : Rational := faceCoordinate axis box (!saved.rising)

/-- The original coordinate of the higher-valued perpendicular face. -/
@[expose] public def far : Rational := faceCoordinate axis box saved.rising

/-- The physical side containing the selected low or high corner. -/
@[expose] public def cornerUpper (kept : Bool) : Bool := if kept then !saved.rising else saved.rising

/-- The corresponding exact original coordinate of that corner. -/
@[expose] public def corner (kept : Bool) : Rational := faceCoordinate axis box (saved.cornerUpper kept)

/-- The exact original edge comparison uses the same whole-cell derivative sign. -/
public theorem lowValue_le {clock parameter : Rational}
    (clockInside : (axisSpan axis.other box).Contains clock)
    (inside : (axisSpan axis box).Contains parameter) :
    clipValue model (fiberPoint axis clock saved.near) ≤ clipValue model (fiberPoint axis clock parameter) := by
  cases direction : saved.rising
  · have near_eq : saved.near = (axisSpan axis box).upper := by
      unfold near
      rw [direction]
      rfl
    rw [near_eq]
    by_cases first : parameter < (axisSpan axis box).upper
    · have observed := saved.ranges.oriented_lt saved.rising saved.regular clockInside inside
        ⟨(axisSpan axis box).valid, le_rfl⟩ first
      rw [direction] at observed
      change -clipValue model (fiberPoint axis clock parameter) <
        -clipValue model (fiberPoint axis clock (axisSpan axis box).upper) at observed
      have reverse := Arithmetic.neg_lt_neg_direct observed
      rw [neg_neg, neg_neg] at reverse
      exact reverse.le
    · have same := Basic.le_antisymm _ _ inside.2 (Arithmetic.le_of_not_gt_direct first)
      rw [same]
  · have near_eq : saved.near = (axisSpan axis box).lower := by
      unfold near
      rw [direction]
      rfl
    rw [near_eq]
    by_cases last : (axisSpan axis box).lower < parameter
    · have observed := saved.ranges.oriented_lt saved.rising saved.regular clockInside
        ⟨le_rfl, (axisSpan axis box).valid⟩ inside last
      rw [direction] at observed
      exact observed.le
    · have same := Basic.le_antisymm _ _ inside.1 (Arithmetic.le_of_not_gt_direct last)
      rw [same]

/-- Every original pivot value is bounded above by the value on its higher original face. -/
public theorem highValue_ge {clock parameter : Rational}
    (clockInside : (axisSpan axis.other box).Contains clock)
    (inside : (axisSpan axis box).Contains parameter) :
    clipValue model (fiberPoint axis clock parameter) ≤ clipValue model (fiberPoint axis clock saved.far) := by
  cases direction : saved.rising
  · have far_eq : saved.far = (axisSpan axis box).lower := by unfold far; rw [direction]; rfl
    rw [far_eq]
    by_cases strictly : (axisSpan axis box).lower < parameter
    · have observed := saved.ranges.oriented_lt saved.rising saved.regular clockInside
        ⟨le_rfl, (axisSpan axis box).valid⟩ inside strictly
      rw [direction] at observed
      change -clipValue model (fiberPoint axis clock (axisSpan axis box).lower) <
        -clipValue model (fiberPoint axis clock parameter) at observed
      have reversed := Arithmetic.neg_lt_neg_direct observed
      rw [neg_neg, neg_neg] at reversed
      exact reversed.le
    · rw [Basic.le_antisymm _ _ inside.1 (Arithmetic.le_of_not_gt_direct strictly)]
  · have far_eq : saved.far = (axisSpan axis box).upper := by unfold far; rw [direction]; rfl
    rw [far_eq]
    by_cases strictly : parameter < (axisSpan axis box).upper
    · have observed := saved.ranges.oriented_lt saved.rising saved.regular clockInside inside
        ⟨(axisSpan axis box).valid, le_rfl⟩ strictly
      rw [direction] at observed
      exact observed.le
    · rw [Basic.le_antisymm _ _ inside.2 (Arithmetic.le_of_not_gt_direct strictly)]

end TurnDirection

set_option genInjectivity false in
/-- The checker retains the three literal corner values used by an original adjacent-face turn. -/
public structure TurnValues {model : Sparse Rational 2} {box : Box}
    (horizontal : TurnDirection model box .x) (vertical : TurnDirection model box .y) (kept : Bool) where
  /-- The selected original minimum or maximum corner of the turn. -/
  near : Rational
  /-- The other original vertex on the selected horizontal edge. -/
  farX : Rational
  /-- The other original vertex on the selected vertical edge. -/
  farY : Rational
  /-- The selected vertex retains its literal original value. -/
  near_eq : near = clipValue model ⟨horizontal.corner kept, vertical.corner kept⟩
  /-- The original horizontal endpoint retains its literal original value. -/
  farX_eq : farX = clipValue model ⟨horizontal.corner (!kept), vertical.corner kept⟩
  /-- The original vertical endpoint retains its literal original value. -/
  farY_eq : farY = clipValue model ⟨horizontal.corner kept, vertical.corner (!kept)⟩

namespace TurnValues

/-- Observe the original three vertices once. -/
public def observe {model : Sparse Rational 2} {box : Box}
    (horizontal : TurnDirection model box .x) (vertical : TurnDirection model box .y) (kept : Bool) :
    TurnValues horizontal vertical kept :=
  ⟨clipValue model ⟨horizontal.corner kept, vertical.corner kept⟩,
    clipValue model ⟨horizontal.corner (!kept), vertical.corner kept⟩,
    clipValue model ⟨horizontal.corner kept, vertical.corner (!kept)⟩, rfl, rfl, rfl⟩

/-- Both adjacent sides have strict crossings with the selected original corner sign. -/
@[expose] public def Occurs {model : Sparse Rational 2} {box : Box} {kept : Bool}
    {horizontal : TurnDirection model box .x} {vertical : TurnDirection model box .y}
    (values : TurnValues horizontal vertical kept) : Prop :=
  if kept then values.near < 0 ∧ 0 < values.farX ∧ 0 < values.farY
  else 0 < values.near ∧ values.farX < 0 ∧ values.farY < 0

/-- Decide the three original signs for their given corner type. -/
public instance {model : Sparse Rational 2} {box : Box} {kept : Bool}
    {horizontal : TurnDirection model box .x} {vertical : TurnDirection model box .y}
    (values : TurnValues horizontal vertical kept) : Decidable values.Occurs := by
  unfold Occurs
  split <;> infer_instance

end TurnValues

set_option genInjectivity false in
/-- A contour turn at an original strictly kept or discarded corner and its two adjacent crossed edges.

Both partial derivatives retain strict signs on the original contact
leaf. The three checked corner values witness the two original crossings
and determine the direction around the selected corner.
-/
public structure ContactTurn {model : Sparse Rational 2} {source} (cell : ClipCell model source) where
  /-- The original numerical clip retained the possible contact. -/
  contact : cell.unresolved = true
  /-- Both leaf widths are strictly positive. -/
  proper : cell.sample.box.Proper
  /-- The original strict horizontal derivative interval. -/
  horizontal : TurnDirection model cell.sample.box .x
  /-- The original strict vertical derivative interval. -/
  vertical : TurnDirection model cell.sample.box .y
  /-- Whether the original adjacent sides meet at the kept minimum or discarded maximum corner. -/
  keptCorner : Bool
  /-- The actual three original vertex observations. -/
  values : TurnValues horizontal vertical keptCorner
  /-- The selected corner and its two neighboring vertices have opposite strict signs. -/
  occurs : values.Occurs

namespace ContactTurn

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source}
variable (saved : ContactTurn cell)

/-- The entering axis on the original two sides at the minimum corner. -/
@[expose] public def minimumEntryAxis : Axis :=
  if saved.horizontal.rising = saved.vertical.rising then .x else .y

/-- The other corner has the opposite entry among the two actual pivot axes. -/
@[expose] public def entryAxis : Axis :=
  if saved.keptCorner then saved.minimumEntryAxis else saved.minimumEntryAxis.other

/-- The other adjacent original edge is the exit. -/
@[expose] public def exitAxis : Axis := saved.entryAxis.other

/-- The positive contour tangent's inward component on the corresponding minimum-corner side. -/
@[expose] public def minimumInwardComponent (axis : Axis) (tag : Canonical) : Rational :=
  match axis with
  | .x => orientedValue saved.vertical.rising (clipTangent model tag).im
  | .y => orientedValue saved.horizontal.rising (clipTangent model tag).re

/-- The positive contour tangent's inward component on the original selected side. -/
@[expose] public def inwardComponent (axis : Axis) (tag : Canonical) : Rational :=
  orientedValue saved.keptCorner (saved.minimumInwardComponent axis tag)

/-- Reversing an orientation with a strictly positive component gives a negative component. -/
private theorem reverse_negative (sign : Bool) {value : Rational}
    (positive : 0 < orientedValue sign value) : orientedValue (!sign) value < 0 := by
  cases sign
  · have turned := Arithmetic.neg_lt_neg_direct positive
    change -(-value) < -0 at turned
    rw [neg_neg, neg_zero] at turned
    exact turned
  · have turned := Arithmetic.neg_lt_neg_direct positive
    change -value < -0 at turned
    rw [neg_zero] at turned
    exact turned

/-- The original tangent has the two signed inward components for the minimum-corner sides.

At each near side the other original derivative fixes the inward
coordinate direction. The two signed components of the actual quarter
turn of the original gradient determine these incidences.
-/
private theorem minimum_enters_leaves {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    0 < saved.minimumInwardComponent saved.minimumEntryAxis tag ∧
      saved.minimumInwardComponent saved.minimumEntryAxis.other tag < 0 := by
  have xPositive : 0 < orientedValue saved.horizontal.rising (clipDerivative model .x tag) :=
    saved.horizontal.regular.trans_le
      (orientedRange_contains saved.horizontal.rising (saved.horizontal.ranges.derivative_inside inside)).1
  have yPositive : 0 < orientedValue saved.vertical.rising (clipDerivative model .y tag) :=
    saved.vertical.regular.trans_le
      (orientedRange_contains saved.vertical.rising (saved.vertical.ranges.derivative_inside inside)).1
  have xNegative := reverse_negative saved.horizontal.rising xPositive
  have yNegative := reverse_negative saved.vertical.rising yPositive
  have componentX : saved.minimumInwardComponent .x tag =
      orientedValue saved.vertical.rising (clipDerivative model .x tag) := rfl
  have componentY : saved.minimumInwardComponent .y tag =
      orientedValue saved.horizontal.rising (-clipDerivative model .y tag) := rfl
  cases xSign : saved.horizontal.rising <;> cases ySign : saved.vertical.rising
  · have chosen : saved.minimumEntryAxis = .x := by unfold minimumEntryAxis; rw [xSign, ySign]; rfl
    rw [chosen, componentX, show Axis.x.other = Axis.y from rfl, componentY, xSign, ySign]
    rw [xSign] at xPositive
    rw [ySign] at yNegative
    refine ⟨xPositive, ?_⟩
    change -(-clipDerivative model .y tag) < 0
    rw [neg_neg]
    exact yNegative
  · have chosen : saved.minimumEntryAxis = .y := by unfold minimumEntryAxis; rw [xSign, ySign]; rfl
    rw [chosen, componentY, show Axis.y.other = Axis.x from rfl, componentX, xSign, ySign]
    rw [ySign] at yPositive
    rw [xSign] at xNegative
    refine ⟨?_, xNegative⟩
    change 0 < -(-clipDerivative model .y tag)
    rw [neg_neg]
    exact yPositive
  · have chosen : saved.minimumEntryAxis = .y := by unfold minimumEntryAxis; rw [xSign, ySign]; rfl
    rw [chosen, componentY, show Axis.y.other = Axis.x from rfl, componentX, xSign, ySign]
    rw [ySign] at yPositive
    rw [xSign] at xNegative
    exact ⟨yPositive, xNegative⟩
  · have chosen : saved.minimumEntryAxis = .x := by unfold minimumEntryAxis; rw [xSign, ySign]; rfl
    rw [chosen, componentX, show Axis.x.other = Axis.y from rfl, componentY, xSign, ySign]
    rw [xSign] at xPositive
    rw [ySign] at yNegative
    exact ⟨xPositive, yNegative⟩

/-- The positive tangent enters and leaves the original selected faces in their retained order. -/
public theorem tangent_enters_leaves {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    0 < saved.inwardComponent saved.entryAxis tag ∧ saved.inwardComponent saved.exitAxis tag < 0 := by
  have original := saved.minimum_enters_leaves inside
  unfold inwardComponent exitAxis entryAxis
  cases kept : saved.keptCorner
  · rw [ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
    have twice : saved.minimumEntryAxis.other.other = saved.minimumEntryAxis := by
      cases saved.minimumEntryAxis <;> rfl
    rw [twice]
    change 0 < -saved.minimumInwardComponent saved.minimumEntryAxis.other tag ∧
      -saved.minimumInwardComponent saved.minimumEntryAxis tag < 0
    have enters := Arithmetic.neg_lt_neg_direct original.2
    have leaves := Arithmetic.neg_lt_neg_direct original.1
    rw [neg_zero] at enters leaves
    exact ⟨enters, leaves⟩
  · exact original

/-- The actual original adjacent side of an admitted pivot. -/
@[expose] public def sideUpper : Axis → Bool
  | .x => saved.vertical.cornerUpper saved.keptCorner
  | .y => saved.horizontal.cornerUpper saved.keptCorner

/-- The fixed transverse coordinate of the original adjacent side. -/
@[expose] public def clock (axis : Axis) : Rational := faceCoordinate axis.other cell.sample.box (saved.sideUpper axis)

/-- The original chosen pivot is normalized by its retained derivative sign. -/
@[expose] public def rising : Axis → Bool
  | .x => saved.horizontal.rising
  | .y => saved.vertical.rising

/-- The original coarse bracket consumes the cached inside and outside vertex values. -/
private def edgeBracket (model : Sparse Rational 2) (axis : Axis) (rising : Bool) (clock : Rational)
    (span : Bounds) (inside outside : Rational)
    (inRead : inside = clipValue model (fiberPoint axis clock (if rising then span.lower else span.upper)))
    (outRead : outside = clipValue model (fiberPoint axis clock (if rising then span.upper else span.lower)))
    (negative : inside < 0) (positive : 0 < outside) : Bracket (fiberValue model axis rising clock) 0 := by
  cases rising
  · exact Bracket.ofValues span (-outside) (-inside) (congrArg (fun value : Rational => -value) outRead)
      (congrArg (fun value : Rational => -value) inRead)
      ((Arithmetic.neg_lt_neg_direct positive).le.trans_eq (by decide +kernel))
      ((show (0 : Rational) = -0 by decide +kernel).trans_le (Arithmetic.neg_lt_neg_direct negative).le)
  · exact Bracket.ofValues span inside outside inRead outRead negative.le positive.le

/-- The original edge bracket keeps the entire starting parameter span. -/
private theorem edgeBracket_interval (model : Sparse Rational 2) (axis : Axis) (rising : Bool)
    (clock : Rational) (span : Bounds) (inside outside : Rational)
    (inRead : inside = clipValue model (fiberPoint axis clock (if rising then span.lower else span.upper)))
    (outRead : outside = clipValue model (fiberPoint axis clock (if rising then span.upper else span.lower)))
    (negative : inside < 0) (positive : 0 < outside) :
    (edgeBracket model axis rising clock span inside outside inRead outRead negative positive).interval = span := by
  cases rising <;> rfl

/-- Two actual adjacent sides reuse their original corner values in the same increasing fiber brackets. -/
public def initial (axis : Axis) : Bracket (fiberValue model axis (saved.rising axis) (saved.clock axis)) 0 := by
  cases saved with
  | mk _ _ horizontal vertical kept values occurs =>
    cases kept <;> cases axis
    · exact edgeBracket model .x horizontal.rising (vertical.corner false) (axisSpan .x cell.sample.box)
          values.farX values.near (values.farX_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases horizontal.rising <;> rfl))
          (values.near_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases horizontal.rising <;> rfl)) occurs.2.1 occurs.1
    · exact edgeBracket model .y vertical.rising (horizontal.corner false) (axisSpan .y cell.sample.box)
          values.farY values.near (values.farY_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases vertical.rising <;> rfl))
          (values.near_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases vertical.rising <;> rfl)) occurs.2.2 occurs.1
    · exact edgeBracket model .x horizontal.rising (vertical.corner true) (axisSpan .x cell.sample.box)
          values.near values.farX (values.near_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases horizontal.rising <;> rfl))
          (values.farX_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases horizontal.rising <;> rfl)) occurs.1 occurs.2.1
    · exact edgeBracket model .y vertical.rising (horizontal.corner true) (axisSpan .y cell.sample.box)
          values.near values.farY (values.near_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases vertical.rising <;> rfl))
          (values.farY_eq.trans (by
            unfold TurnDirection.corner TurnDirection.cornerUpper
            cases vertical.rising <;> rfl)) occurs.1 occurs.2.2

/-- Independently refine an original directed turn endpoint on its own actual side. -/
public def bracket (axis : Axis) (depth : Nat) :
    Bracket (fiberValue model axis (saved.rising axis) (saved.clock axis)) 0 :=
  Bracket.latest ((saved.initial axis).refine depth)

/-- Each original adjacent-side enclosure stays in the selected original edge. -/
public theorem bracket_within (axis : Axis) (depth : Nat) :
    (saved.bracket axis depth).interval.Refines (axisSpan axis cell.sample.box) := by
  have initialWithin : (saved.initial axis).interval = axisSpan axis cell.sample.box := by
    cases saved with
    | mk _ _ _ _ kept _ occurs =>
      cases kept <;> cases axis
      · exact edgeBracket_interval _ _ _ _ _ _ _ _ _ occurs.2.1 occurs.1
      · exact edgeBracket_interval _ _ _ _ _ _ _ _ _ occurs.2.2 occurs.1
      · exact edgeBracket_interval _ _ _ _ _ _ _ _ _ occurs.1 occurs.2.1
      · exact edgeBracket_interval _ _ _ _ _ _ _ _ _ occurs.1 occurs.2.2
  rw [← initialWithin]
  exact (saved.initial axis).refine_latest_refines depth

/-- For a kept turn the far abscissa face is outside by the other original derivative sign. -/
public theorem farX_outside (kept : saved.keptCorner = true) {ordinate : Rational}
    (inside : (axisSpan .y cell.sample.box).Contains ordinate) :
    0 < clipValue model ⟨saved.horizontal.far, ordinate⟩ := by
  cases saved with
  | mk _ _ horizontal vertical kind values occurs =>
    have selected : kind = true := kept
    cases selected
    have far : (axisSpan .x cell.sample.box).Contains horizontal.far := by
      unfold TurnDirection.far
      cases horizontal.rising
      · exact ⟨le_rfl, (axisSpan .x cell.sample.box).valid⟩
      · exact ⟨(axisSpan .x cell.sample.box).valid, le_rfl⟩
    have positive : 0 < values.farX := occurs.2.1
    rw [values.farX_eq] at positive
    exact positive.trans_le (vertical.lowValue_le far inside)

/-- For a kept turn the far ordinate face is outside by the other original derivative sign. -/
public theorem farY_outside (kept : saved.keptCorner = true) {abscissa : Rational}
    (inside : (axisSpan .x cell.sample.box).Contains abscissa) :
    0 < clipValue model ⟨abscissa, saved.vertical.far⟩ := by
  cases saved with
  | mk _ _ horizontal vertical kind values occurs =>
    have selected : kind = true := kept
    cases selected
    have far : (axisSpan .y cell.sample.box).Contains vertical.far := by
      unfold TurnDirection.far
      cases vertical.rising
      · exact ⟨le_rfl, (axisSpan .y cell.sample.box).valid⟩
      · exact ⟨(axisSpan .y cell.sample.box).valid, le_rfl⟩
    have positive : 0 < values.farY := occurs.2.2
    rw [values.farY_eq] at positive
    exact positive.trans_le (horizontal.lowValue_le far inside)

set_option genInjectivity false in
/-- Both original turn endpoint brackets are retained at the selected depth. -/
public structure AtDepth (cell : ClipCell model source) (depth : Nat) where
  /-- The original admitted local adjacent-face turn. -/
  turn : ContactTurn cell
  /-- The original horizontal side's sampled bracket. -/
  horizontal : Bracket (fiberValue model .x (turn.rising .x) (turn.clock .x)) 0
  /-- The original vertical side's sampled bracket. -/
  vertical : Bracket (fiberValue model .y (turn.rising .y) (turn.clock .y)) 0
  /-- The stored horizontal bracket follows the original finite bisection. -/
  horizontal_eq : horizontal = turn.bracket .x depth
  /-- The stored vertical bracket follows the original finite bisection. -/
  vertical_eq : vertical = turn.bracket .y depth

/-- Observe both original bracket endpoints once for subsequent incidence reads. -/
public def atDepth (depth : Nat) : AtDepth cell depth :=
  ⟨saved, saved.bracket .x depth, saved.bracket .y depth, rfl, rfl⟩

end ContactTurn

set_option genInjectivity false in
/-- The original finite adjacent-face check, with the exact missing derivative or vertex evidence. -/
public inductive TurnOutcome {model : Sparse Rational 2} {source} (cell : ClipCell model source)
  | resolved (separate : cell.unresolved = false)
  | collapsed (contact : cell.unresolved = true) (invalid : ¬ cell.sample.box.Proper)
  | horizontalUnresolved (ranges : FiberRanges model cell.sample.box .x) (contains : ranges.secants.Contains 0)
  | verticalUnresolved (horizontal : TurnDirection model cell.sample.box .x)
      (ranges : FiberRanges model cell.sample.box .y) (contains : ranges.secants.Contains 0)
  | cornersUnresolved (horizontal : TurnDirection model cell.sample.box .x)
      (vertical : TurnDirection model cell.sample.box .y) (values : TurnValues horizontal vertical true)
      (unproved : ¬ values.Occurs) (opposite : TurnValues horizontal vertical false)
      (oppositeUnproved : ¬ opposite.Occurs)
  | admitted (turn : ContactTurn cell)

/-- Check the original adjacent-face configuration on a retained contact sample. -/
public def ClipCell.inspectTurn {model : Sparse Rational 2} {source}
    (cell : ClipCell model source) : TurnOutcome cell :=
  if contact : cell.unresolved = true then
    let box := cell.sample.box
    if proper : box.xLower < box.xUpper ∧ box.yLower < box.yUpper then
      match TurnDirection.inspect model box .x with
      | .inl missing => .horizontalUnresolved missing.val missing.property
      | .inr xSign =>
        match TurnDirection.inspect model box .y with
        | .inl missing => .verticalUnresolved xSign missing.val missing.property
        | .inr ySign =>
          let values := TurnValues.observe xSign ySign true
          if valid : values.Occurs then
            .admitted ⟨contact, proper, xSign, ySign, true, values, valid⟩
          else
            let opposite := TurnValues.observe xSign ySign false
            if oppositeValid : opposite.Occurs then
              .admitted ⟨contact, proper, xSign, ySign, false, opposite, oppositeValid⟩
            else .cornersUnresolved xSign ySign values valid opposite oppositeValid
    else .collapsed contact proper
  else .resolved (match computed : cell.unresolved with
    | false => rfl
    | true => False.elim (contact computed))

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
