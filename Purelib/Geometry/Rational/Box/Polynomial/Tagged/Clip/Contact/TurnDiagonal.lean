module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Turn
public import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original radial crossings on the two sectors of an adjacent contact turn -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.ConvexCombination (segmentParameter segmentParameter_bounds segmentParameter_interpolates)
open Interval.Bisection (Bracket)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source}
variable (saved : ContactTurn cell)

/-- Follow a coordinate from the selected turn corner to its actual opposite original face. -/
@[expose] public def outward {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) (time : Rational) : Rational :=
  let first := direction.corner kept
  let last := direction.corner (!kept)
  first + time * (last - first)

/-- The exact affine coefficients of the original outbound coordinate. -/
public theorem outward_affine {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) (time : Rational) :
    outward direction kept time =
      direction.corner kept + (direction.corner (!kept) - direction.corner kept) * time := by
  unfold outward
  dsimp only
  ring1

/-- The original coordinate at either end of the signed direction belongs to its physical interval. -/
private theorem corner_inside {box : Box} {axis : Axis} (direction : TurnDirection model box axis) (kept : Bool) :
    (axisSpan axis box).Contains (direction.corner kept) := by
  unfold TurnDirection.corner faceCoordinate
  cases direction.cornerUpper kept
  · exact ⟨le_rfl, (axisSpan axis box).valid⟩
  · exact ⟨(axisSpan axis box).valid, le_rfl⟩

/-- The actual outward read remains in the original direction's coordinate interval. -/
public theorem outward_inside {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    (axisSpan axis box).Contains (outward direction kept time) :=
  Box.coordinate_between (corner_inside direction kept) (corner_inside direction (!kept)) inside

/-- Travelling out from the original selected lower face increases the physical coordinate. -/
public theorem outward_forward {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    {kept : Bool} (fromLower : direction.cornerUpper kept = false)
    (toUpper : direction.cornerUpper (!kept) = true)
    (proper : (axisSpan axis box).lower < (axisSpan axis box).upper) {first last : Rational}
    (ordered : first < last) : outward direction kept first < outward direction kept last := by
  unfold outward TurnDirection.corner faceCoordinate
  rw [fromLower, toUpper]
  exact Arithmetic.add_lt_add_left_direct
    (Arithmetic.mul_lt_mul_of_pos_right_direct ordered (Arithmetic.sub_pos_direct proper)) _

/-- Travelling out from the original selected upper face decreases the physical coordinate. -/
public theorem outward_backward {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    {kept : Bool} (fromUpper : direction.cornerUpper kept = true)
    (toLower : direction.cornerUpper (!kept) = false)
    (proper : (axisSpan axis box).lower < (axisSpan axis box).upper) {first last : Rational}
    (ordered : first < last) : outward direction kept last < outward direction kept first := by
  let span := axisSpan axis box
  have reversed := Arithmetic.neg_lt_neg_direct
    (Arithmetic.mul_lt_mul_of_pos_right_direct ordered (Arithmetic.sub_pos_direct proper))
  have fact (time : Rational) : -(time * (span.upper - span.lower)) = time * (span.lower - span.upper) := by ring1
  rw [fact, fact] at reversed
  unfold outward TurnDirection.corner faceCoordinate
  rw [fromUpper, toLower]
  exact Arithmetic.add_lt_add_left_direct reversed _

/-- Along an original outward coordinate, the corner-signed original value strictly increases. -/
private theorem outward_strict {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) (proper : (axisSpan axis box).lower < (axisSpan axis box).upper)
    {clock first last : Rational} (across : (axisSpan axis.other box).Contains clock)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) (earlier : first < last) :
    orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept first))) <
      orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept last))) := by
  let a := outward direction kept first
  let b := outward direction kept last
  have aLoc := outward_inside direction kept firstInside
  have bLoc := outward_inside direction kept lastInside
  have cmp {low high : Rational} (a : (axisSpan axis box).Contains low)
      (b : (axisSpan axis box).Contains high) (order : low < high) :=
    direction.ranges.oriented_lt direction.rising direction.regular across a b order
  have moving (fromLower : direction.cornerUpper kept = false) (toUpper : direction.cornerUpper (!kept) = true) :=
    outward_forward direction fromLower toUpper proper earlier
  have returning (fromUpper : direction.cornerUpper kept = true) (toLower : direction.cornerUpper (!kept) = false) :=
    outward_backward direction fromUpper toLower proper earlier
  change orientedValue kept (clipValue model (fiberPoint axis clock a)) <
    orientedValue kept (clipValue model (fiberPoint axis clock b))
  cases kept <;> cases directionSign : direction.rising
  · have forward := moving
      (show direction.cornerUpper false = false by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
      (show direction.cornerUpper true = true by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
    have value := cmp aLoc bLoc forward
    rw [directionSign] at value
    exact value
  · have backward := returning
      (show direction.cornerUpper false = true by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
      (show direction.cornerUpper true = false by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
    have value := cmp bLoc aLoc backward
    rw [directionSign] at value
    exact Arithmetic.neg_lt_neg_direct value
  · have backward := returning
      (show direction.cornerUpper true = true by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
      (show direction.cornerUpper false = false by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
    have value := cmp bLoc aLoc backward
    rw [directionSign] at value
    change -clipValue model (fiberPoint axis clock b) < -clipValue model (fiberPoint axis clock a) at value
    have original := Arithmetic.neg_lt_neg_direct value
    rw [neg_neg, neg_neg] at original
    exact original
  · have forward := moving
      (show direction.cornerUpper true = false by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
      (show direction.cornerUpper false = true by unfold TurnDirection.cornerUpper; rw [directionSign]; rfl)
    have value := cmp aLoc bLoc forward
    rw [directionSign] at value
    exact value

/-- Follow the literal original leaf diagonal from the selected corner to its opposite vertex. -/
public def diagonalPoint (time : Rational) : Canonical :=
  ⟨outward saved.horizontal saved.keptCorner time, outward saved.vertical saved.keptCorner time⟩

/-- The original clipping polynomial on this actual diagonal, oriented away from the selected corner. -/
public def diagonalValue (time : Rational) : Rational :=
  orientedValue saved.keptCorner (clipValue model (saved.diagonalPoint time))

/-- The original leaf contains every retained sample of its source diagonal. -/
public theorem diagonalPoint_inside {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    cell.sample.box.Contains (saved.diagonalPoint time) :=
  let x := outward_inside saved.horizontal saved.keptCorner inside
  let y := outward_inside saved.vertical saved.keptCorner inside
  ⟨x.1, x.2, y.1, y.2⟩

/-- The original diagonal has one strictly ordered zero crossing in its corner-signed clock. -/
public theorem diagonalValue_strict {first last : Rational} (firstInside : 0 ≤ first ∧ first ≤ 1)
    (lastInside : 0 ≤ last ∧ last ≤ 1) (advance : first < last) :
    saved.diagonalValue first < saved.diagonalValue last := by
  have y := outward_inside saved.vertical saved.keptCorner firstInside
  have x := outward_inside saved.horizontal saved.keptCorner lastInside
  have horizontal := outward_strict saved.horizontal saved.keptCorner saved.proper.1 y firstInside lastInside advance
  have vertical := outward_strict saved.vertical saved.keptCorner saved.proper.2 x firstInside lastInside advance
  exact horizontal.trans vertical

/-- The outward interpolation reads the original selected endpoint at zero. -/
private theorem outward_zero {box : Box} {axis : Axis} (direction : TurnDirection model box axis) (kept : Bool) :
    outward direction kept 0 = direction.corner kept := by
  unfold outward
  dsimp only
  ring1

/-- The outward interpolation reads the original opposite endpoint at one. -/
private theorem outward_one {box : Box} {axis : Axis} (direction : TurnDirection model box axis) (kept : Bool) :
    outward direction kept 1 = direction.corner (!kept) := by
  unfold outward
  dsimp only
  ring1

/-- The original corner values and the checked second directional secant straddle zero on the diagonal. -/
public theorem diagonal_signs : saved.diagonalValue 0 < 0 ∧ 0 < saved.diagonalValue 1 := by
  have atZero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1 := by decide +kernel
  have atOne : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1 := by decide +kernel
  have ordered : (0 : Rational) < 1 := by decide +kernel
  cases saved with
  | mk contact proper horizontal vertical kept values occurs =>
    have across := corner_inside horizontal (!kept)
    have far := outward_strict vertical kept proper.2 across atZero atOne ordered
    rw [outward_zero, outward_one] at far
    cases kept
    · have near := occurs.1
      have exit := occurs.2.1
      rw [values.near_eq] at near
      rw [values.farX_eq] at exit
      have advance := Arithmetic.neg_lt_neg_direct exit
      rw [neg_zero] at advance
      constructor
      · unfold diagonalValue diagonalPoint
        dsimp only
        rw [outward_zero, outward_zero]
        have signedNear := Arithmetic.neg_lt_neg_direct near
        rw [neg_zero] at signedNear
        exact signedNear
      · unfold diagonalValue diagonalPoint
        dsimp only
        rw [outward_one, outward_one]
        exact advance.trans far
    · have near := occurs.1
      have exit := occurs.2.1
      rw [values.near_eq] at near
      rw [values.farX_eq] at exit
      constructor
      · unfold diagonalValue diagonalPoint
        dsimp only
        rw [outward_zero, outward_zero]
        exact near
      · unfold diagonalValue diagonalPoint
        dsimp only
        rw [outward_one, outward_one]
        exact exit.trans far

/-- The starting bracket uses both literal diagonal endpoints and their checked signs. -/
private def diagonalInitial : Bracket saved.diagonalValue 0 :=
  Bracket.ofInterval saved.diagonalValue 0 ⟨0, 1, by decide +kernel⟩
    saved.diagonal_signs.1.le saved.diagonal_signs.2.le

/-- Retain a root enclosure on the actual original diagonal at the requested finite depth. -/
public def diagonalBracket (depth : Nat) : Bracket saved.diagonalValue 0 :=
  Bracket.latest (saved.diagonalInitial.refine depth)

/-- The entire nonlinear diagonal enclosure remains in the original unit segment. -/
public theorem diagonalBracket_within (depth : Nat) :
    0 ≤ (saved.diagonalBracket depth).interval.lower ∧ (saved.diagonalBracket depth).interval.upper ≤ 1 :=
  saved.diagonalInitial.refine_latest_refines depth

/-- Every later diagonal enclosure refines its earlier original enclosure. -/
public theorem diagonalBracket_refines {first last : Nat} (ordered : first ≤ last) :
    (saved.diagonalBracket last).interval.Refines (saved.diagonalBracket first).interval :=
  saved.diagonalInitial.refine_latest_refines_between ordered

/-- Strictly clear points along the actual diagonal have their original corner-side signs. -/
public theorem diagonalBracket_signs (depth : Nat) {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    (time < (saved.diagonalBracket depth).interval.lower → saved.diagonalValue time < 0) ∧
      ((saved.diagonalBracket depth).interval.upper < time → 0 < saved.diagonalValue time) := by
  let bracket := saved.diagonalBracket depth
  have within := saved.diagonalBracket_within depth
  constructor
  · intro before
    have near : 0 ≤ bracket.interval.lower ∧ bracket.interval.lower ≤ 1 :=
      ⟨within.1, bracket.interval.valid.trans within.2⟩
    exact (saved.diagonalValue_strict inside near before).trans_le (bracket.lower_eq ▸ bracket.below)
  · intro after
    have far : 0 ≤ bracket.interval.upper ∧ bracket.interval.upper ≤ 1 :=
      ⟨within.1.trans bracket.interval.valid, within.2⟩
    exact (bracket.upper_eq ▸ bracket.above).trans_lt (saved.diagonalValue_strict far inside after)

/-- A nondecreasing outward clock has a nondecreasing corner-signed original coordinate reading. -/
private theorem outward_le {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) (proper : (axisSpan axis box).lower < (axisSpan axis box).upper)
    {clock first last : Rational} (across : (axisSpan axis.other box).Contains clock)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) (order : first ≤ last) :
    orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept first))) ≤
      orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept last))) := by
  by_cases advance : first < last
  · exact (outward_strict direction kept proper across firstInside lastInside advance).le
  · rw [Basic.le_antisymm _ _ order (Arithmetic.le_of_not_gt_direct advance)]

/-- The actual original sector ray reaches the opposite face in the displayed full coordinate.

The other coordinate advances by its supplied fraction of that same
outer displacement. The two sectors use the same original diagonal at
unit transverse fraction.
-/
@[expose] public def sectorPoint (full : Axis) (fraction time : Rational) : Canonical :=
  match full with
  | .x => ⟨outward saved.horizontal saved.keptCorner time, outward saved.vertical saved.keptCorner (fraction * time)⟩
  | .y => ⟨outward saved.horizontal saved.keptCorner (fraction * time), outward saved.vertical saved.keptCorner time⟩

/-- The original signed polynomial follows the displayed ray in its original leaf. -/
@[expose] public def sectorValue (full : Axis) (fraction time : Rational) : Rational :=
  orientedValue saved.keptCorner (clipValue model (saved.sectorPoint full fraction time))

/-- The product of two unit parameters stays in the same unit interval. -/
public theorem unit_mul {first last : Rational} (left : 0 ≤ first ∧ first ≤ 1) (right : 0 ≤ last ∧ last ≤ 1) :
    0 ≤ first * last ∧ first * last ≤ 1 :=
  ⟨Arithmetic.mul_nonneg_direct left.1 right.1,
    (Arithmetic.mul_le_mul_of_nonneg_left_direct right.2 left.1).trans
      ((Fraction.Field.mul_one_direct first).trans_le left.2)⟩

/-- Every contained sector tag is a point of the original rectangular leaf. -/
public theorem sectorPoint_inside (full : Axis) {fraction time : Rational} (across : 0 ≤ fraction ∧ fraction ≤ 1)
    (inside : 0 ≤ time ∧ time ≤ 1) : cell.sample.box.Contains (saved.sectorPoint full fraction time) := by
  have sub := unit_mul across inside
  cases full
  · have x := outward_inside saved.horizontal saved.keptCorner inside
    have y := outward_inside saved.vertical saved.keptCorner sub
    exact ⟨x.1, x.2, y.1, y.2⟩
  · have x := outward_inside saved.horizontal saved.keptCorner sub
    have y := outward_inside saved.vertical saved.keptCorner inside
    exact ⟨x.1, x.2, y.1, y.2⟩

/-- The zero angular fraction is the genuine original crossed face of its selected sector. -/
public theorem sectorPoint_side (full : Axis) (time : Rational) :
    saved.sectorPoint full 0 time =
      fiberPoint full (saved.clock full)
        (match full with
        | .x => outward saved.horizontal saved.keptCorner time
        | .y => outward saved.vertical saved.keptCorner time) := by
  cases full
  · dsimp only [sectorPoint]
    rw [Fraction.Field.zero_mul_direct, outward_zero]
    rfl
  · dsimp only [sectorPoint]
    rw [Fraction.Field.zero_mul_direct, outward_zero]
    rfl

/-- Both original sectors agree on the literal diagonal for every clock parameter. -/
public theorem sectorPoint_diagonal (full : Axis) (time : Rational) :
    saved.sectorPoint full 1 time = saved.diagonalPoint time := by
  cases full <;> unfold sectorPoint diagonalPoint <;> rw [Fraction.Field.one_mul]

/-- Each genuine original sector ray has a strictly increasing corner-signed polynomial reading.

The full coordinate has a strictly positive original secant, and the
other one may be stationary, including the two original outer side rays.
-/
public theorem sectorValue_strict (full : Axis) {fraction first last : Rational} (across : 0 ≤ fraction ∧ fraction ≤ 1)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) (before : first < last) :
    saved.sectorValue full fraction first < saved.sectorValue full fraction last := by
  have subEarly := unit_mul across firstInside
  have subLate := unit_mul across lastInside
  have subForward := Arithmetic.mul_le_mul_of_nonneg_left_direct before.le across.1
  cases full
  · have y := outward_inside saved.vertical saved.keptCorner subEarly
    have x := outward_inside saved.horizontal saved.keptCorner lastInside
    have horizontal := outward_strict saved.horizontal saved.keptCorner saved.proper.1 y firstInside lastInside before
    have vertical := outward_le saved.vertical saved.keptCorner saved.proper.2 x subEarly subLate subForward
    exact horizontal.trans_le vertical
  · have y := outward_inside saved.vertical saved.keptCorner firstInside
    have x := outward_inside saved.horizontal saved.keptCorner subLate
    have horizontal := outward_le saved.horizontal saved.keptCorner saved.proper.1 y subEarly subLate subForward
    have vertical := outward_strict saved.vertical saved.keptCorner saved.proper.2 x firstInside lastInside before
    exact horizontal.trans_lt vertical

/-- The two original neighboring vertices both have positive corner-signed readings. -/
private theorem neighboring_signs :
    0 < orientedValue saved.keptCorner (clipValue model
      ⟨saved.horizontal.corner (!saved.keptCorner), saved.vertical.corner saved.keptCorner⟩) ∧
    0 < orientedValue saved.keptCorner (clipValue model
      ⟨saved.horizontal.corner saved.keptCorner, saved.vertical.corner (!saved.keptCorner)⟩) := by
  cases saved with
  | mk contact proper horizontal vertical kept values occurs =>
    cases kept
    · have x := Arithmetic.neg_lt_neg_direct occurs.2.1
      have y := Arithmetic.neg_lt_neg_direct occurs.2.2
      rw [neg_zero, values.farX_eq] at x
      rw [neg_zero, values.farY_eq] at y
      exact ⟨x, y⟩
    · exact ⟨values.farX_eq ▸ occurs.2.1, values.farY_eq ▸ occurs.2.2⟩

/-- The actual selected vertex and opposite wall have strict opposite signs on every retained radial sector. -/
public theorem sector_signs (full : Axis) {fraction : Rational} (across : 0 ≤ fraction ∧ fraction ≤ 1) :
    saved.sectorValue full fraction 0 < 0 ∧ 0 < saved.sectorValue full fraction 1 := by
  have atZero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1 := by decide +kernel
  have original := saved.diagonal_signs.1
  have sides := saved.neighboring_signs
  cases full
  · constructor
    · unfold sectorValue sectorPoint
      rw [Fraction.Field.mul_zero_direct]
      exact original
    · have inside := corner_inside saved.horizontal (!saved.keptCorner)
      have monotone := outward_le saved.vertical saved.keptCorner saved.proper.2 inside atZero across across.1
      rw [outward_zero] at monotone
      dsimp only [sectorValue, sectorPoint]
      rw [Fraction.Field.mul_one_direct, outward_one]
      exact sides.1.trans_le monotone
  · constructor
    · unfold sectorValue sectorPoint
      rw [Fraction.Field.mul_zero_direct]
      exact original
    · have inside := corner_inside saved.vertical (!saved.keptCorner)
      have monotone := outward_le saved.horizontal saved.keptCorner saved.proper.1 inside atZero across across.1
      rw [outward_zero] at monotone
      dsimp only [sectorValue, sectorPoint]
      rw [Fraction.Field.mul_one_direct, outward_one]
      exact sides.2.trans_le monotone

/-- The exact original nonlinear root bracket starts at both literal sector endpoints. -/
@[expose] public def sectorInitial (full : Axis) {fraction : Rational} (across : 0 ≤ fraction ∧ fraction ≤ 1) :
    Bracket (saved.sectorValue full fraction) 0 :=
  let signs := saved.sector_signs full across
  Bracket.ofInterval (saved.sectorValue full fraction) 0 ⟨0, 1, by decide +kernel⟩ signs.1.le signs.2.le

/-- Retain the exact original nonlinear root enclosure along any normalized ray of either adjacent sector. -/
@[expose] public def sectorBracket (full : Axis) {fraction : Rational} (across : 0 ≤ fraction ∧ fraction ≤ 1)
    (depth : Nat) :
    Bracket (saved.sectorValue full fraction) 0 :=
  Bracket.latest ((saved.sectorInitial full across).refine depth)

/-- A simultaneous bisection preserves coincident bounds when the original midpoint readings coincide. -/
private theorem paired_bisect {first last : Rational → Rational} (left : Bracket first 0) (right : Bracket last 0)
    (agrees : ∀ time, first time = last time) (same : left.interval = right.interval) :
    left.bisect.interval = right.bisect.interval := by
  have mid := congrArg rootMidpoint same
  have sampled : first (rootMidpoint left.interval) = last (rootMidpoint right.interval) :=
    (agrees _).trans (congrArg last mid)
  dsimp only [Bracket.bisect]
  by_cases below : first (rootMidpoint left.interval) ≤ 0
  · have also : last (rootMidpoint right.interval) ≤ 0 := sampled ▸ below
    rw [dite_eq_left below, dite_eq_left also]
    exact (Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨mid, congrArg Bounds.upper same⟩
  · have also : ¬ last (rootMidpoint right.interval) ≤ 0 := sampled ▸ below
    rw [dite_eq_right below, dite_eq_right also]
    exact (Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨congrArg Bounds.lower same, mid⟩

/-- Both full sectors use exactly the same bisection enclosure on their shared original diagonal. -/
public theorem sectorBracket_diagonal (full : Axis) (across : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)
    (depth : Nat) : (saved.sectorBracket full across depth).interval = (saved.diagonalBracket depth).interval := by
  have agrees (time : Rational) : saved.sectorValue full 1 time = saved.diagonalValue time :=
    congrArg (fun point => orientedValue saved.keptCorner (clipValue model point))
      (saved.sectorPoint_diagonal full time)
  unfold sectorBracket diagonalBracket
  induction depth with
  | zero => rfl
  | succ depth same =>
    rw [Bracket.refine_latest_succ, Bracket.refine_latest_succ]
    exact paired_bisect _ _ agrees same

/-- Each actual sector bracket stays on the original ray. -/
public theorem sectorBracket_within (full : Axis) {fraction : Rational} (across : 0 ≤ fraction ∧ fraction ≤ 1)
    (depth : Nat) :
    0 ≤ (saved.sectorBracket full across depth).interval.lower ∧
      (saved.sectorBracket full across depth).interval.upper ≤ 1 :=
  (saved.sectorInitial full across).refine_latest_refines depth

/-- Both exterior portions of the same radial bracket have their exact original signed values. -/
public theorem sectorBracket_signs (full : Axis) {fraction time : Rational}
    (across : 0 ≤ fraction ∧ fraction ≤ 1) (inside : 0 ≤ time ∧ time ≤ 1) (depth : Nat) :
    (time < (saved.sectorBracket full across depth).interval.lower → saved.sectorValue full fraction time < 0) ∧
      ((saved.sectorBracket full across depth).interval.upper < time → 0 < saved.sectorValue full fraction time) := by
  let bracket := saved.sectorBracket full across depth
  have within := saved.sectorBracket_within full across depth
  constructor
  · intro before
    have near : 0 ≤ bracket.interval.lower ∧ bracket.interval.lower ≤ 1 :=
      ⟨within.1, bracket.interval.valid.trans within.2⟩
    exact (saved.sectorValue_strict full across inside near before).trans_le (bracket.lower_eq ▸ bracket.below)
  · intro after
    have far : 0 ≤ bracket.interval.upper ∧ bracket.interval.upper ≤ 1 :=
      ⟨within.1.trans bracket.interval.valid, within.2⟩
    exact (bracket.upper_eq ▸ bracket.above).trans_lt (saved.sectorValue_strict full across far inside after)

/-- Read a physical coordinate in the actual outward scale of its original leaf. -/
@[expose] public def outwardParameter {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) (position : Rational) : Rational :=
  segmentParameter (direction.corner kept) (direction.corner (!kept)) position

/-- The original physical corners give the exact endpoints of their coordinate in either orientation. -/
private theorem corner_between {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) {position : Rational} (inside : (axisSpan axis box).Contains position) :
    min (direction.corner kept) (direction.corner (!kept)) ≤ position ∧
      position ≤ max (direction.corner kept) (direction.corner (!kept)) := by
  have opposite : direction.cornerUpper (!kept) = !direction.cornerUpper kept := by
    unfold TurnDirection.cornerUpper
    cases kept <;> cases direction.rising <;> rfl
  unfold TurnDirection.corner
  rw [opposite]
  cases direction.cornerUpper kept
  · exact ⟨(Basic.min_le_left _ _).trans inside.1, inside.2.trans (Basic.le_max_right _ _)⟩
  · exact ⟨(Basic.min_le_right _ _).trans inside.1, inside.2.trans (Basic.le_max_left _ _)⟩

/-- The recovered outward parameter is contained and reads the same original coordinate. -/
public theorem outwardParameter_readback {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) {position : Rational} (inside : (axisSpan axis box).Contains position) :
    let time := outwardParameter direction kept position
    (0 ≤ time ∧ time ≤ 1) ∧ outward direction kept time = position :=
  let between := corner_between direction kept inside
  ⟨segmentParameter_bounds _ _ _ between, segmentParameter_interpolates _ _ _ between⟩

/-- The ratio of a smaller nonnegative outward coordinate to the larger one retains both coordinates exactly. -/
private theorem sectorRatio {small large : Rational} (nonneg : 0 ≤ small) (order : small ≤ large) :
    (0 ≤ small / large ∧ small / large ≤ 1) ∧ (small / large) * large = small := by
  by_cases positive : 0 < large
  · refine ⟨⟨Field.div_nonneg_direct nonneg positive.le, ?_⟩, ?_⟩
    · apply (Field.div_le_iff_pos positive).mpr
      rw [Fraction.Field.one_mul]
      exact order
    · exact Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  · have largeZero : large = 0 :=
      Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive) (nonneg.trans order)
    have smallZero : small = 0 := Basic.le_antisymm _ _ (order.trans_eq largeZero) nonneg
    rw [largeZero, smallZero, Fraction.Field.div_zero_direct, Fraction.Field.mul_zero_direct]
    exact ⟨⟨le_rfl, by decide +kernel⟩, rfl⟩

set_option genInjectivity false in
/-- Exact coordinates of one original rectangular point in a selected radial sector. -/
public structure SectorCoordinates (point : Canonical) where
  /-- The original coordinate that reaches its full opposite face first. -/
  full : Axis
  /-- The other original coordinate's normalized fraction. -/
  fraction : Rational
  /-- The actual radius in that full coordinate. -/
  time : Rational
  /-- The other coordinate fraction lies in the unit interval. -/
  fractionInside : 0 ≤ fraction ∧ fraction ≤ 1
  /-- The actual radius lies in the unit interval. -/
  timeInside : 0 ≤ time ∧ time ≤ 1
  /-- These are coordinates of the same original point. -/
  readback : saved.sectorPoint full fraction time = point

/-- Assign every point in the original leaf to one of the two certified radial sectors.

A diagonal tie selects the horizontal full coordinate consistently. At
the selected corner both outward coordinates vanish and the selected
ray parameter is zero.
-/
public def sectorCoordinates (point : Canonical) (inside : cell.sample.box.Contains point) :
    SectorCoordinates saved point := by
  let x := outwardParameter saved.horizontal saved.keptCorner point.re
  let y := outwardParameter saved.vertical saved.keptCorner point.im
  have xRead := outwardParameter_readback saved.horizontal saved.keptCorner ⟨inside.1, inside.2.1⟩
  have yRead := outwardParameter_readback saved.vertical saved.keptCorner inside.2.2
  by_cases horizontal : y ≤ x
  · have ratio := sectorRatio yRead.1.1 horizontal
    refine ⟨.x, y / x, x, ratio.1, xRead.1, ?_⟩
    unfold sectorPoint
    dsimp only
    rw [ratio.2]
    exact Purelib.Data.Gaussian.Basic.ext xRead.2 yRead.2
  · have vertical : x ≤ y := (Arithmetic.lt_of_not_ge_direct horizontal).le
    have ratio := sectorRatio xRead.1.1 vertical
    refine ⟨.y, x / y, y, ratio.1, yRead.1, ?_⟩
    unfold sectorPoint
    dsimp only
    rw [ratio.2]
    exact Purelib.Data.Gaussian.Basic.ext xRead.2 yRead.2

variable {saved} in
/-- An original rectangular point outside its own radial bracket has the exact corner-side sign. -/
public theorem SectorCoordinates.signed_clip {point : Canonical} (coordinates : SectorCoordinates saved point)
    (depth : Nat) :
    let bracket := saved.sectorBracket coordinates.full coordinates.fractionInside depth
    (coordinates.time < bracket.interval.lower → orientedValue saved.keptCorner (clipValue model point) < 0) ∧
      (bracket.interval.upper < coordinates.time → 0 < orientedValue saved.keptCorner (clipValue model point)) := by
  have signed := saved.sectorBracket_signs coordinates.full coordinates.fractionInside coordinates.timeInside depth
  unfold sectorValue at signed
  rw [coordinates.readback] at signed
  exact signed

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn
