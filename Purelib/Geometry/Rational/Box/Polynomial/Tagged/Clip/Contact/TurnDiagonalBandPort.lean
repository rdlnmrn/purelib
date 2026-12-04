module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnDiagonalBand
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnLift
-- The exact physical representative reads the same already retained port bracket.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.PortsRefinement
-- The radial refinement proof reduces the original outbound coordinate normalization.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnDiagonal
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Preserve original physical port representatives under angular root refinement -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.AtDepth

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.ConvexCombination (segmentParameter)
open Interval.Bisection (Bracket)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (arc : AtDepth cell depth)

/-- Normalize the original keyed endpoint parameter in its actual original radial frame. -/
private def portParameter (axis : Axis) (position : Rational) : Rational :=
  match axis with
  | .x => outwardParameter arc.turn.horizontal arc.turn.keptCorner position
  | .y => outwardParameter arc.turn.vertical arc.turn.keptCorner position

/-- Keep both ordered endpoints in the same actual coordinate scale. -/
private def normalized (parameter : Rational → Rational) (raw : Bounds) : Bounds :=
  let first := parameter raw.lower
  let last := parameter raw.upper
  ⟨min first last, max first last, (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩

/-- The displayed bracket is exactly the original physical port enclosure in its radial frame. -/
public def portInterval (full : Axis) (steps : Nat) : Bounds :=
  normalized (arc.portParameter full) ((arc.sidePort full).refinedBracket steps).interval

/-- A weakly ordered radius scale preserves endpoint inclusion for nested physical brackets. -/
private theorem normalized_preserves {parameter : Rational → Rational} {inner outer : Bounds}
    (increasing : ∀ {first last}, first ≤ last → parameter first ≤ parameter last) (within : inner.Refines outer) :
    (normalized parameter inner).Refines (normalized parameter outer) := by
  have a := increasing inner.valid
  have b := increasing outer.valid
  change min (parameter outer.lower) (parameter outer.upper) ≤ min (parameter inner.lower) (parameter inner.upper) ∧
    max (parameter inner.lower) (parameter inner.upper) ≤ max (parameter outer.lower) (parameter outer.upper)
  rw [Basic.min_eq_left a, Basic.min_eq_left b, Basic.max_eq_right a, Basic.max_eq_right b]
  exact ⟨increasing within.1, increasing within.2⟩

/-- A reversed affine radius scale preserves inclusion after ordering the actual images. -/
private theorem normalized_reverses {parameter : Rational → Rational} {inner outer : Bounds}
    (decreasing : ∀ {first last}, first ≤ last → parameter last ≤ parameter first) (within : inner.Refines outer) :
    (normalized parameter inner).Refines (normalized parameter outer) := by
  have a := decreasing inner.valid
  have b := decreasing outer.valid
  change min (parameter outer.lower) (parameter outer.upper) ≤ min (parameter inner.lower) (parameter inner.upper) ∧
    max (parameter inner.lower) (parameter inner.upper) ≤ max (parameter outer.lower) (parameter outer.upper)
  rw [Basic.min_eq_right a, Basic.min_eq_right b, Basic.max_eq_left a, Basic.max_eq_left b]
  exact ⟨decreasing within.2, decreasing within.1⟩

/-- The original constructive segment parameter sends nested physical intervals to nested radial intervals. -/
private theorem segment_normalized_refines (origin terminal : Rational) {inner outer : Bounds}
    (within : inner.Refines outer) :
    (normalized (segmentParameter origin terminal) inner).Refines
      (normalized (segmentParameter origin terminal) outer) := by
  by_cases forward : origin ≤ terminal
  · apply normalized_preserves _ within
    intro first last before
    unfold segmentParameter
    rw [ite_eq_left forward, ite_eq_left forward]
    by_cases stationary : origin = terminal
    · rw [stationary, show terminal - terminal = 0 by ring1]
      simp only [Fraction.Field.div_zero_direct]
      exact le_rfl
    · have strict : origin < terminal :=
        ⟨forward, fun reverse => stationary (Basic.le_antisymm _ _ forward reverse)⟩
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.sub_le_sub_right_direct before origin)
        (Field.inv_pos_direct (Arithmetic.sub_pos_direct strict)).le
  · apply normalized_reverses _ within
    intro first last before
    unfold segmentParameter
    rw [ite_eq_right forward, ite_eq_right forward,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have strict := Arithmetic.lt_of_not_ge_direct forward
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.sub_le_sub_left_direct before origin)
      (Field.inv_pos_direct (Arithmetic.sub_pos_direct strict)).le

/-- Further physical bisection preserves the same original normalized radial enclosure. -/
public theorem portInterval_refines (full : Axis) {first last : Nat} (ordered : first ≤ last) :
    (arc.portInterval full last).Refines (arc.portInterval full first) := by
  unfold portInterval
  have contained : ((arc.sidePort full).refinedBracket last).interval.Refines
      ((arc.sidePort full).refinedBracket first).interval :=
    (arc.sidePort full).bracket.refine_latest_refines_between ordered
  cases full
  · exact segment_normalized_refines _ _ contained
  · exact segment_normalized_refines _ _ contained

/-- The actual refined physical root remains in the original leaf's corresponding pivot span. -/
private theorem portInterval_physical (full : Axis) (steps : Nat) :
    ((arc.sidePort full).refinedBracket steps).interval.Refines (axisSpan full cell.sample.box) := by
  have first := (arc.sidePort full).refinedBracket_within steps
  have original : (arc.sidePort full).bracket.interval.Refines (axisSpan full cell.sample.box) := by
    cases full
    · unfold sidePort
      dsimp only
      rw [arc.horizontal_eq]
      exact arc.turn.bracket_within .x depth
    · unfold sidePort
      dsimp only
      rw [arc.vertical_eq]
      exact arc.turn.bracket_within .y depth
  exact ⟨original.1.trans first.1, first.2.trans original.2⟩

/-- Both original endpoint radii stay on the exact original unit ray. -/
public theorem portInterval_inside (full : Axis) (steps : Nat) :
    0 ≤ (arc.portInterval full steps).lower ∧ (arc.portInterval full steps).upper ≤ 1 := by
  let raw := ((arc.sidePort full).refinedBracket steps).interval
  have physical := arc.portInterval_physical full steps
  have lo : (axisSpan full cell.sample.box).Contains raw.lower :=
    ⟨physical.1, raw.valid.trans physical.2⟩
  have hi : (axisSpan full cell.sample.box).Contains raw.upper :=
    ⟨physical.1.trans raw.valid, physical.2⟩
  cases full
  · have first := (outwardParameter_readback arc.turn.horizontal arc.turn.keptCorner lo).1
    have last := (outwardParameter_readback arc.turn.horizontal arc.turn.keptCorner hi).1
    exact ⟨Basic.le_min first.1 last.1, Basic.max_le first.2 last.2⟩
  · have first := (outwardParameter_readback arc.turn.vertical arc.turn.keptCorner lo).1
    have last := (outwardParameter_readback arc.turn.vertical arc.turn.keptCorner hi).1
    exact ⟨Basic.le_min first.1 last.1, Basic.max_le first.2 last.2⟩

/-- A radial affine scale carries the midpoint of an unordered endpoint pair to its physical midpoint. -/
private theorem outward_midpoint {box : Box} {full : Axis} (direction : TurnDirection model box full)
    (kept : Bool) (first last : Rational) :
    outward direction kept ((min first last + max first last) / 2) =
      (outward direction kept first + outward direction kept last) / 2 := by
  have total : min first last + max first last = first + last := by
    rcases Basic.le_total first last with order | order
    · rw [Basic.min_eq_left order, Basic.max_eq_right order]
    · rw [Basic.min_eq_right order, Basic.max_eq_left order]
      ring1
  rw [total, outward_affine, outward_affine, outward_affine]
  let origin := direction.corner kept
  let slope := direction.corner (!kept) - origin
  have nonzero : (2 : Rational) ≠ 0 := by decide +kernel
  change origin + slope * ((first + last) / 2) =
    ((origin + slope * first) + (origin + slope * last)) / 2
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  calc
    _ = origin * 2 + slope * (((first + last) / 2) * 2) := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; ring1

/-- The normalized outer bracket's midpoint reads the exact same refined physical port representative.

This holds for either physical pivot orientation, so a neighboring cell
can use a different physical scale or a proper subedge without moving
the common representative.
-/
public theorem portInterval_tag (full : Axis) (steps : Nat) :
    arc.turn.sectorPoint full 0 (rootMidpoint (arc.portInterval full steps)) =
      (arc.sidePort full).refinedTag steps := by
  let raw := ((arc.sidePort full).refinedBracket steps).interval
  have physical := arc.portInterval_physical full steps
  have lo : (axisSpan full cell.sample.box).Contains raw.lower :=
    ⟨physical.1, raw.valid.trans physical.2⟩
  have hi : (axisSpan full cell.sample.box).Contains raw.upper :=
    ⟨physical.1.trans raw.valid, physical.2⟩
  have map (direction : TurnDirection model cell.sample.box full) :
      outward direction arc.turn.keptCorner
        ((min (outwardParameter direction arc.turn.keptCorner raw.lower)
             (outwardParameter direction arc.turn.keptCorner raw.upper) +
          max (outwardParameter direction arc.turn.keptCorner raw.lower)
            (outwardParameter direction arc.turn.keptCorner raw.upper)) / 2) = rootMidpoint raw := by
    rw [outward_midpoint,
      (outwardParameter_readback direction arc.turn.keptCorner lo).2,
      (outwardParameter_readback direction arc.turn.keptCorner hi).2]
    rfl
  unfold ContactPort.refinedTag
  rw [arc.turn.sectorPoint_side]
  cases full
  · exact congrArg (arc.sidePort .x).point (map arc.turn.horizontal)
  · exact congrArg (arc.sidePort .y).point (map arc.turn.vertical)

/-- The normalized ends carry the retained raw signs, with swapping when the physical radius reverses. -/
private theorem normalized_values {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) (clock : Rational) (raw : Bracket (fiberValue model axis direction.rising clock) 0)
    (within : raw.interval.Refines (axisSpan axis box))
    (proper : (axisSpan axis box).lower < (axisSpan axis box).upper) :
    let radius := normalized (outwardParameter direction kept) raw.interval
    let signed (time : Rational) := orientedValue kept
      (clipValue model (fiberPoint axis clock (outward direction kept time)))
    signed radius.lower = (if direction.cornerUpper kept then -raw.upperValue else raw.lowerValue) ∧
      signed radius.upper = (if direction.cornerUpper kept then -raw.lowerValue else raw.upperValue) := by
  let first := outwardParameter direction kept raw.interval.lower
  let last := outwardParameter direction kept raw.interval.upper
  have a := outwardParameter_readback direction kept ⟨within.1, raw.interval.valid.trans within.2⟩
  have b := outwardParameter_readback direction kept ⟨within.1.trans raw.interval.valid, within.2⟩
  have inverseA : outward direction kept first = raw.interval.lower := a.2
  have inverseB : outward direction kept last = raw.interval.upper := b.2
  have rotate : direction.cornerUpper (!kept) = !direction.cornerUpper kept := by
    unfold TurnDirection.cornerUpper
    generalize direction.rising = rising
    cases kept <;> cases rising <;> rfl
  have signChoice : (if direction.cornerUpper kept then !direction.rising else direction.rising) = kept := by
    unfold TurnDirection.cornerUpper
    generalize direction.rising = rising
    cases kept <;> cases rising <;> rfl
  let signed (time : Rational) := orientedValue kept
    (clipValue model (fiberPoint axis clock (outward direction kept time)))
  change signed (min first last) = _ ∧ signed (max first last) = _
  generalize frame : direction.cornerUpper kept = upper
  cases upper
  · have ends : direction.cornerUpper (!kept) = true := by rw [rotate, frame]; rfl
    have ordered : first ≤ last := by
      by_cases known : first ≤ last
      · exact known
      · have reverse := outward_forward direction frame ends proper (Arithmetic.lt_of_not_ge_direct known)
        rw [inverseA, inverseB] at reverse
        exact False.elim (reverse.not_ge raw.interval.valid)
    rw [frame] at signChoice
    change direction.rising = kept at signChoice
    rw [Basic.min_eq_left ordered, Basic.max_eq_right ordered]
    change signed first = raw.lowerValue ∧ signed last = raw.upperValue
    have exactOrder (position : Rational) : orientedValue kept position = orientedValue direction.rising position :=
      congrArg (fun rising => orientedValue rising position) signChoice.symm
    constructor
    · unfold signed
      rw [inverseA, exactOrder]
      exact raw.lower_eq.symm
    · unfold signed
      rw [inverseB, exactOrder]
      exact raw.upper_eq.symm
  · have ends : direction.cornerUpper (!kept) = false := by rw [rotate, frame]; rfl
    have ordered : last ≤ first := by
      by_cases known : last ≤ first
      · exact known
      · have reverse := outward_backward direction frame ends proper (Arithmetic.lt_of_not_ge_direct known)
        rw [inverseA, inverseB] at reverse
        exact False.elim (reverse.not_ge raw.interval.valid)
    rw [frame] at signChoice
    change (!direction.rising) = kept at signChoice
    rw [Basic.min_eq_right ordered, Basic.max_eq_left ordered]
    change signed last = -raw.upperValue ∧ signed first = -raw.lowerValue
    have reversed (position : Rational) : orientedValue kept position = -orientedValue direction.rising position := by
      rw [← signChoice]
      generalize direction.rising = rising
      cases rising
      · change position = -(-position)
        ring1
      · rfl
    constructor
    · unfold signed
      rw [inverseB, reversed]
      exact congrArg Neg.neg raw.upper_eq.symm
    · unfold signed
      rw [inverseA, reversed]
      exact congrArg Neg.neg raw.lower_eq.symm

/-- Both normalized port values come from its retained signed physical endpoint samples. -/
public theorem portInterval_values (full : Axis) (steps : Nat) :
    let bounds := arc.portInterval full steps
    let read := (arc.sidePort full).refinedBracket steps
    let reverse := match full with
      | .x => arc.turn.horizontal.cornerUpper arc.turn.keptCorner
      | .y => arc.turn.vertical.cornerUpper arc.turn.keptCorner
    arc.turn.sectorValue full 0 bounds.lower = (if reverse then -read.upperValue else read.lowerValue) ∧
      arc.turn.sectorValue full 0 bounds.upper = (if reverse then -read.lowerValue else read.upperValue) := by
  have contained := arc.portInterval_physical full steps
  have onSide (radius : Rational) := arc.turn.sectorPoint_side full radius
  unfold sectorValue
  dsimp only
  rw [onSide, onSide]
  cases full
  · exact normalized_values arc.turn.horizontal arc.turn.keptCorner (arc.turn.clock .x)
      ((arc.sidePort .x).refinedBracket steps) contained arc.turn.proper.1
  · exact normalized_values arc.turn.vertical arc.turn.keptCorner (arc.turn.clock .y)
      ((arc.sidePort .y).refinedBracket steps) contained arc.turn.proper.2

/-- Read a normalized original-ray bracket from the cached physical endpoint values.

A reversed outward direction swaps and negates the original signed
samples. The original physical bracket is refined once, and its actual
polynomial evaluations are retained in either frame.
-/
public def portRay (full : Axis) (steps : Nat) : Bracket (arc.turn.sectorValue full 0) 0 := by
  let read := (arc.sidePort full).refinedBracket steps
  let interval := normalized (arc.portParameter full) read.interval
  let reversed := match full with
    | .x => arc.turn.horizontal.cornerUpper arc.turn.keptCorner
    | .y => arc.turn.vertical.cornerUpper arc.turn.keptCorner
  let first := if reversed then -read.upperValue else read.lowerValue
  let last := if reversed then -read.lowerValue else read.upperValue
  have values : arc.turn.sectorValue full 0 interval.lower = first ∧
      arc.turn.sectorValue full 0 interval.upper = last := arc.portInterval_values full steps
  have signs : first ≤ 0 ∧ 0 ≤ last := by
    unfold first last
    by_cases reverse : reversed = true
    · rw [ite_eq_left reverse, ite_eq_left reverse]
      have zero : -(0 : Rational) = 0 := by decide +kernel
      exact ⟨(Arithmetic.neg_le_neg_direct read.above).trans_eq zero,
        zero.symm.trans_le (Arithmetic.neg_le_neg_direct read.below)⟩
    · rw [ite_eq_right reverse, ite_eq_right reverse]
      exact ⟨read.below, read.above⟩
  exact Bracket.ofValues interval first last values.1.symm values.2.symm signs.1 signs.2

/-- The ray bracket uses exactly the normalized bounds of the same physical port. -/
public theorem portRay_interval (full : Axis) (steps : Nat) :
    (arc.portRay full steps).interval = arc.portInterval full steps := by
  unfold portRay portInterval
  rfl

/-- Original matched physical keys have the identical normalized bracket midpoint when read as physical points. -/
public theorem portInterval_join {other : ClipCell model source} {otherDepth : Nat}
    (next : AtDepth other otherDepth) (axis nextAxis : Axis) (steps : Nat)
    (keys : (arc.sidePort axis).key = (next.sidePort nextAxis).key) :
    arc.turn.sectorPoint axis 0 (rootMidpoint (arc.portInterval axis steps)) =
      next.turn.sectorPoint nextAxis 0 (rootMidpoint (next.portInterval nextAxis steps)) :=
  (arc.portInterval_tag axis steps).trans
    (((arc.sidePort axis).refinedTag_eq_of_key_eq (next.sidePort nextAxis) keys steps).trans
      (next.portInterval_tag nextAxis steps).symm)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn.AtDepth
