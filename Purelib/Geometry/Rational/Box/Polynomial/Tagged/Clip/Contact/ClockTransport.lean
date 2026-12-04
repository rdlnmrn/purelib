module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockChord
-- The refinement comparison reduces the original fiber request at both depths.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
import Purelib.Data.Rat.Interval.SplitTransport
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Box
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Transport from the original port chord to checked nonlinear clipping fibers -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper lower_lt_midpoint midpoint_lt_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- The exact signed clock of an endpoint of the original midpoint chord. -/
@[expose] public def chordTime (exit : Bool) : Rational :=
  orientedValue piece.forwardClock ((piece.port false).axis.other.read (piece.port exit).tag)

/-- The original midpoint chord has strictly ordered clock endpoints when its exit is placed. -/
public theorem chordTime_before (placed : (piece.port true).Placed) :
    chordTime piece false < chordTime piece true := piece.portChord_forward placed

/-- Evaluate the actual midpoint chord on the original signed transverse clock.

The two endpoints are the same retained port tags that enter the ordered
midpoint polygon. The pivot interpolation neither changes the original
clipping equation nor evaluates a root.
-/
@[expose] public def chordPivot (time : Rational) : Rational :=
  let fraction := (time - chordTime piece false) / (chordTime piece true - chordTime piece false)
  let pivot := (piece.port false).axis
  let first := pivot.read (piece.port false).tag
  let last := pivot.read (piece.port true).tag
  first + fraction * (last - first)

/-- The affine clock reads back the same two retained midpoint polygon endpoints. -/
public theorem chordPivot_endpoints (placed : (piece.port true).Placed) :
    chordPivot piece (chordTime piece false) = (piece.port false).axis.read (piece.port false).tag ∧
      chordPivot piece (chordTime piece true) = (piece.port false).axis.read (piece.port true).tag := by
  let first := chordTime piece false
  let last := chordTime piece true
  have positive : 0 < last - first := Arithmetic.sub_pos_direct (chordTime_before piece placed)
  have unity : (last - first) / (last - first) = 1 :=
    Fraction.Field.mul_right_cancel_of_ne positive.ne'
      ((Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').trans (Fraction.Field.one_mul _).symm)
  constructor
  · unfold chordPivot
    change (piece.port false).axis.read (piece.port false).tag +
      ((first - first) / (last - first)) * _ = _
    rw [show first - first = 0 by ring1, Fraction.Field.zero_div_direct]
    ring1
  · unfold chordPivot
    change (piece.port false).axis.read (piece.port false).tag +
      ((last - first) / (last - first)) * _ = _
    rw [unity]
    ring1

set_option genInjectivity false in
/-- A checked rational pivot transport at one actual clock of the midpoint chord.

The nonlinear target remains the same original finite root bracket,
including its source observation and its requested bisection depth.
Both splits lie strictly within the original pivot walls.
-/
public structure ChordFiber (time : Rational) (rootDepth : Nat) where
  /-- The original admitted full clock used in the clipping observation. -/
  clock : piece.Clock
  /-- The displayed clock belongs to the true original leaf span. -/
  clockInside : (clock.fullSpan piece).Contains time
  /-- The exact same clock also belongs to the retained midpoint chord. -/
  chordInside : chordTime piece false ≤ time ∧ time ≤ chordTime piece true
  /-- The original bracket returned by the exact nonlinear fiber query. -/
  bracket : Bracket (value piece time) 0
  /-- The same bracket lies on the original full pivot interval. -/
  within : bracket.interval.Refines (pivotSpan piece)
  /-- The finite query returned this exact bracket. -/
  observed : checkFiber piece time rootDepth = .bracketed bracket within
  /-- The original midpoint chord lies strictly within the two original pivot walls. -/
  chordProper : (pivotSpan piece).lower < chordPivot piece time ∧
    chordPivot piece time < (pivotSpan piece).upper
  /-- The checked nonlinear target midpoint lies inside those same walls. -/
  bracketProper : (pivotSpan piece).lower < rootMidpoint bracket.interval ∧
    rootMidpoint bracket.interval < (pivotSpan piece).upper

set_option genInjectivity false in
/-- Outcomes of transporting a midpoint chord on one checked original clock fiber. -/
public inductive ChordFiberCheck (time : Rational) (rootDepth : Nat)
  | ready (fiber : ChordFiber piece time rootDepth)
  | clockOutside (failed : ¬ (chordTime piece false ≤ time ∧ time ≤ chordTime piece true))
  | chordOnWall (failed : ¬ ((pivotSpan piece).lower < chordPivot piece time ∧
      chordPivot piece time < (pivotSpan piece).upper))
  | fiberUnresolved (lower upper : Rational)
      (lower_eq : lower = value piece time (pivotSpan piece).lower)
      (upper_eq : upper = value piece time (pivotSpan piece).upper)
      (failed : ¬ (lower ≤ 0 ∧ 0 ≤ upper))
      (observed : checkFiber piece time rootDepth = .unresolved lower upper lower_eq upper_eq failed)

/-- Check the two pivot splits for an original clock sample of the midpoint chord.

The observation calls the original fiber request at exactly the supplied
clock and depth. A wall or missing sign bracket retains its failed strict
comparison or original signed observations.
-/
public def checkChordFiber (clock : piece.Clock) (time : Rational) (inside : (clock.fullSpan piece).Contains time)
    (rootDepth : Nat) : ChordFiberCheck piece time rootDepth :=
  if onChord : chordTime piece false ≤ time ∧ time ≤ chordTime piece true then
    if proper : (pivotSpan piece).lower < chordPivot piece time ∧ chordPivot piece time < (pivotSpan piece).upper then
      match observed : checkFiber piece time rootDepth with
      | .unresolved lower upper low high failed => .fiberUnresolved lower upper low high failed observed
      | .bracketed bracket within =>
        have width : 0 < bracket.interval.width :=
          (checkFiber_width_eq piece time rootDepth bracket within observed).symm ▸ rootBracketWidth_pos piece rootDepth
        have nondegenerate : bracket.interval.lower < bracket.interval.upper := Arithmetic.lt_of_sub_pos_direct width
        .ready ⟨clock, inside, onChord, bracket, within, observed, proper,
          within.1.trans_lt (lower_lt_midpoint _ nondegenerate), (midpoint_lt_upper _ nondegenerate).trans_le within.2⟩
    else .chordOnWall proper
  else .clockOutside onChord

namespace ChordFiber

open Interval.SplitTransport

variable {piece} {time : Rational} {rootDepth : Nat} (fiber : ChordFiber piece time rootDepth)

/-- Rescale the two sides of the actual midpoint chord toward the actual original bracket midpoint. -/
public def forward (pivot : Rational) : Rational :=
  onBounds (pivotSpan piece) (chordPivot piece time) (rootMidpoint fiber.bracket.interval) pivot

/-- Transport back across the same physical walls by interchanging the original splits. -/
public def backward (pivot : Rational) : Rational :=
  onBounds (pivotSpan piece) (rootMidpoint fiber.bracket.interval) (chordPivot piece time) pivot

/-- The two original physical walls remain fixed and the original chord reaches the actual bracket midpoint. -/
public theorem forward_readback :
    fiber.forward ((pivotSpan piece).lower) = (pivotSpan piece).lower ∧
      fiber.forward ((pivotSpan piece).upper) = (pivotSpan piece).upper ∧
      fiber.forward (chordPivot piece time) = rootMidpoint fiber.bracket.interval :=
  onBounds_readback (pivotSpan piece) fiber.chordProper

/-- The forward transport preserves strict physical order. -/
public theorem forward_increasing {first last : Rational} (before : first < last) :
    fiber.forward first < fiber.forward last :=
  onBounds_increasing (pivotSpan piece) fiber.chordProper fiber.bracketProper before

/-- Both transports remain in their original physical pivot interval. -/
public theorem inside {pivot : Rational} (within : (pivotSpan piece).Contains pivot) :
    (pivotSpan piece).Contains (fiber.forward pivot) ∧ (pivotSpan piece).Contains (fiber.backward pivot) :=
  ⟨onBounds_inside (pivotSpan piece) fiber.chordProper fiber.bracketProper within,
    onBounds_inside (pivotSpan piece) fiber.bracketProper fiber.chordProper within⟩

/-- The two rational transports are exact inverses on the retained fiber. -/
public theorem inverse (pivot : Rational) :
    fiber.backward (fiber.forward pivot) = pivot ∧ fiber.forward (fiber.backward pivot) = pivot :=
  ⟨onBounds_reverse (pivotSpan piece) fiber.chordProper fiber.bracketProper,
    onBounds_reverse (pivotSpan piece) fiber.bracketProper fiber.chordProper⟩

/-- The same source request bisects a common original initial bracket at both depths. -/
private theorem fiber_bracket_refines {laterDepth : Nat} (ordered : rootDepth ≤ laterDepth)
    (first last : Bracket (value piece time) 0)
    (firstWithin : first.interval.Refines (pivotSpan piece)) (lastWithin : last.interval.Refines (pivotSpan piece))
    (earlier : checkFiber piece time rootDepth = .bracketed first firstWithin)
    (refined : checkFiber piece time laterDepth = .bracketed last lastWithin) :
    last.interval.Refines first.interval := by
  unfold checkFiber at earlier refined
  dsimp only at earlier refined
  split at earlier
  · rename_i signs
    rw [dite_eq_left signs] at refined
    cases earlier
    cases refined
    exact Bracket.refine_latest_refines_between _ ordered
  · cases earlier

/-- The same original fiber's later retained bracket refines its earlier retained bracket. -/
public theorem bracket_refines {laterDepth : Nat} (later : ChordFiber piece time laterDepth)
    (ordered : rootDepth ≤ laterDepth) : later.bracket.interval.Refines fiber.bracket.interval :=
  fiber_bracket_refines ordered _ _ _ _ fiber.observed later.observed

/-- The whole forward lift changes by at most the earlier original root width under further bisection.

Both lifts start from the identical accepted midpoint chord and reevaluate
the original polynomial at the identical clock. No common rational zero
or fixed refinement depth is needed for the uniform comparison.
-/
public theorem forward_difference_le {laterDepth : Nat} (later : ChordFiber piece time laterDepth)
    (ordered : rootDepth ≤ laterDepth) {pivot : Rational} (within : (pivotSpan piece).Contains pivot) :
    Fraction.abs (fiber.forward pivot - later.forward pivot) ≤ rootBracketWidth piece rootDepth := by
  have first : fiber.bracket.interval.Contains (rootMidpoint fiber.bracket.interval) :=
    ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have nested := fiber.bracket_refines later ordered
  have last : fiber.bracket.interval.Contains (rootMidpoint later.bracket.interval) :=
    ⟨nested.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans nested.2⟩
  exact (onBounds_target_difference_le (pivotSpan piece) fiber.chordProper within).trans
    ((Bounds.abs_sub_le_width first last).trans_eq (checkFiber_width_eq piece _ _ _ _ fiber.observed))

/-- A rational parameter strictly below the retained bracket has negative original oriented value. -/
private theorem negative_before {pivot : Rational} (within : (pivotSpan piece).Contains pivot)
    (before : pivot < fiber.bracket.interval.lower) : value piece time pivot < 0 := by
  have lo : (pivotSpan piece).Contains fiber.bracket.interval.lower :=
    ⟨fiber.within.1, fiber.bracket.interval.valid.trans fiber.within.2⟩
  exact (strict_mono piece fiber.clock fiber.clockInside within lo before).trans_le
    (fiber.bracket.lower_eq ▸ fiber.bracket.below)

/-- A rational parameter strictly above the retained bracket has positive original oriented value. -/
private theorem positive_after {pivot : Rational} (within : (pivotSpan piece).Contains pivot)
    (after : fiber.bracket.interval.upper < pivot) : 0 < value piece time pivot := by
  have hi : (pivotSpan piece).Contains fiber.bracket.interval.upper :=
    ⟨fiber.within.1.trans fiber.bracket.interval.valid, fiber.within.2⟩
  exact (fiber.bracket.upper_eq ▸ fiber.bracket.above).trans_lt
    (strict_mono piece fiber.clock fiber.clockInside hi within after)

/-- Outside the transported preimage of the original root enclosure, membership is exactly the chord's side.

The predicate on the right is the retained half of the original midpoint
chord, with its original direction. Queries crossing the true nonlinear
zero remain in the checked enclosure, even when that zero is nonrational.
-/
public theorem clip_iff_chord {pivot : Rational} (within : (pivotSpan piece).Contains pivot)
    (clear : ¬ fiber.bracket.interval.Contains (fiber.forward pivot)) :
    clipValue model (point piece time (fiber.forward pivot)) ≤ 0 ↔
      if (piece.port false).rising then pivot ≤ chordPivot piece time else chordPivot piece time ≤ pivot := by
  have located := (fiber.inside within).1
  have sides := onBounds_sides (x := pivot) (pivotSpan piece) fiber.chordProper fiber.bracketProper
  by_cases before : fiber.forward pivot < fiber.bracket.interval.lower
  · have neg := fiber.negative_before located before
    have near := before.trans_le (lower_le_midpoint fiber.bracket.interval)
    have less := sides.1.mpr near.le
    have notAfter : ¬ chordPivot piece time ≤ pivot := fun after => near.2 (sides.2.mp after)
    unfold value fiberValue orientedValue at neg
    cases rising : (piece.port false).rising
    · rw [rising] at neg
      change -(clipValue model (point piece time (fiber.forward pivot))) < 0 at neg
      have pos := Arithmetic.neg_lt_neg_direct neg
      rw [neg_zero, neg_neg] at pos
      exact ⟨fun nonpos => False.elim (pos.2 nonpos), fun after => False.elim (notAfter after)⟩
    · rw [rising] at neg
      exact ⟨fun _ => less, fun _ => neg.le⟩
  · have after : fiber.bracket.interval.upper < fiber.forward pivot :=
      Arithmetic.lt_of_not_ge_direct fun upper => clear ⟨Arithmetic.le_of_not_gt_direct before, upper⟩
    have pos := fiber.positive_after located after
    have far := (midpoint_le_upper fiber.bracket.interval).trans_lt after
    have greater := sides.2.mpr far.le
    have notBefore : ¬ pivot ≤ chordPivot piece time := fun earlier => far.2 (sides.1.mp earlier)
    unfold value fiberValue orientedValue at pos
    cases rising : (piece.port false).rising
    · rw [rising] at pos
      change 0 < -(clipValue model (point piece time (fiber.forward pivot))) at pos
      have neg := Arithmetic.neg_lt_neg_direct pos
      rw [neg_zero, neg_neg] at neg
      exact ⟨fun _ => greater, fun _ => neg.le⟩
    · rw [rising] at pos
      exact ⟨fun nonpos => False.elim (pos.2 nonpos), fun earlier => False.elim (notBefore earlier)⟩

end ChordFiber

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
