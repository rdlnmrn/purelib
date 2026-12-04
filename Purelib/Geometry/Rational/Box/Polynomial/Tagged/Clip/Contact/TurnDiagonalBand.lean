module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnDiagonal
public import Purelib.Data.Rat.Interval.Bisection.Bracket.Variation
-- Exact angular secants use the original sector reading and its fixed-fiber membership proof.
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Shrinking original nonlinear sector bands on an admitted contact turn -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket leftHalf rightHalf lower_le_midpoint midpoint_le_upper)
open Interval.Bisection renaming midpoint → angularMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source}
variable (saved : ContactTurn cell)

/-- The actual physical width of the selected original axis. -/
private def physicalWidth (axis : Axis) (box : Box) : Rational := (axisSpan axis box).width

/-- The oriented secant bounds of the original fixed polynomial along one original coordinate. -/
private def originalSecants {box : Box} {axis : Axis} (direction : TurnDirection model box axis) : Bounds :=
  orientedRange direction.rising direction.ranges.secants

/-- Both corner signs normalize the original difference with the same physical side length. -/
private theorem corner_difference {box : Box} {axis : Axis} (direction : TurnDirection model box axis)
    (kept : Bool) (drift slope : Rational) :
    orientedValue kept (drift * (direction.corner (!kept) - direction.corner kept) * slope) =
      drift * physicalWidth axis box * orientedValue direction.rising slope := by
  unfold TurnDirection.corner TurnDirection.cornerUpper faceCoordinate orientedValue physicalWidth Bounds.width
  cases kept <;> cases direction.rising <;>
    simp only [-eq_self, Bool.not_true, Bool.not_false, ite_eq_left (rfl : (true : Bool) = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- Orienting the signed original value distributes over its same scalar increment. -/
private theorem oriented_sub (sign : Bool) (last first : Rational) :
    orientedValue sign last - orientedValue sign first = orientedValue sign (last - first) := by
  cases sign
  · change -last - (-first) = -(last - first)
    ring1
  · rfl

/-- The unscaled outward increment is the original normalized coordinate step times its retained signed secant. -/
private theorem outward_factor {box : Box} {axis : Axis} (direction : TurnDirection model box axis) (kept : Bool)
    {clock first last : Rational} (crossing : (axisSpan axis.other box).Contains clock)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    ∃ slope, (originalSecants direction).Contains slope ∧
      orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept last))) -
        orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept first))) =
          (last - first) * physicalWidth axis box * slope := by
  let u := outward direction kept first
  let v := outward direction kept last
  obtain ⟨slope, located, factor⟩ := direction.ranges.factor crossing (outward_inside direction kept firstInside)
    (outward_inside direction kept lastInside)
  have differ : v - u = (last - first) * (direction.corner (!kept) - direction.corner kept) := by
    unfold u v
    rw [outward_affine, outward_affine]
    ring1
  have readback : clipValue model (fiberPoint axis clock v) - clipValue model (fiberPoint axis clock u) =
      (last - first) * (direction.corner (!kept) - direction.corner kept) * slope :=
    factor.trans (congrArg (· * slope) differ)
  refine ⟨orientedValue direction.rising slope, orientedRange_contains _ located, ?_⟩
  exact (oriented_sub kept _ _).trans ((congrArg (orientedValue kept) readback).trans
    (corner_difference direction kept (last - first) slope))

/-- The original fixed-fiber secants bound both directions of every nonnegative outward displacement. -/
private theorem outward_bounds {box : Box} {axis : Axis} (direction : TurnDirection model box axis) (kept : Bool)
    {clock first last : Rational} (crossing : (axisSpan axis.other box).Contains clock)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) (order : first ≤ last) :
    let delta := orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept last))) -
      orientedValue kept (clipValue model (fiberPoint axis clock (outward direction kept first)))
    (last - first) * (physicalWidth axis box * (originalSecants direction).lower) ≤ delta ∧
      delta ≤ (last - first) * (physicalWidth axis box * (originalSecants direction).upper) := by
  obtain ⟨slope, located, measured⟩ := outward_factor direction kept crossing firstInside lastInside
  have size : 0 ≤ (last - first) * physicalWidth axis box :=
    Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct order) (axisSpan axis box).width_nonneg
  dsimp only
  rw [measured]
  exact ⟨(show (last - first) * (physicalWidth axis box * (originalSecants direction).lower) =
        (last - first) * physicalWidth axis box * (originalSecants direction).lower by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct located.1 size),
    (Arithmetic.mul_le_mul_of_nonneg_left_direct located.2 size).trans_eq (by ring1)⟩

/-- A normalized radial step controls the original full-coordinate secant along each sector. -/
public def radialFloor (full : Axis) : Rational :=
  match full with
  | .x => physicalWidth .x cell.sample.box * (originalSecants saved.horizontal).lower
  | .y => physicalWidth .y cell.sample.box * (originalSecants saved.vertical).lower

/-- A unit radial segment has a strictly positive retained growth floor. -/
public theorem radialFloor_pos (full : Axis) : 0 < saved.radialFloor full := by
  cases full
  · exact Arithmetic.mul_pos_direct (Bounds.width_pos saved.proper.1) saved.horizontal.regular
  · exact Arithmetic.mul_pos_direct (Bounds.width_pos saved.proper.2) saved.vertical.regular

/-- The actual transverse original secant bound pays changes of angular fraction. -/
public def angularCeiling (full : Axis) : Rational :=
  match full with
  | .x => physicalWidth .y cell.sample.box * (originalSecants saved.vertical).upper
  | .y => physicalWidth .x cell.sample.box * (originalSecants saved.horizontal).upper

/-- Both actual angular bounds are nonnegative by the retained original sign. -/
public theorem angularCeiling_nonneg (full : Axis) : 0 ≤ saved.angularCeiling full := by
  cases full
  · exact Arithmetic.mul_nonneg_direct (axisSpan .y cell.sample.box).width_nonneg
      (saved.vertical.regular.le.trans (originalSecants saved.vertical).valid)
  · exact Arithmetic.mul_nonneg_direct (axisSpan .x cell.sample.box).width_nonneg
      (saved.horizontal.regular.le.trans (originalSecants saved.horizontal).valid)

/-- The full-coordinate radial secant and the other coordinate's nonnegative motion pay every original radial step. -/
public theorem sectorValue_growth (full : Axis) {fraction first last : Rational}
    (across : 0 ≤ fraction ∧ fraction ≤ 1) (firstInside : 0 ≤ first ∧ first ≤ 1)
    (lastInside : 0 ≤ last ∧ last ≤ 1) (advance : first ≤ last) :
    (last - first) * saved.radialFloor full ≤
      saved.sectorValue full fraction last - saved.sectorValue full fraction first := by
  have subEarly := unit_mul across firstInside
  have subLate := unit_mul across lastInside
  have subForward := Arithmetic.mul_le_mul_of_nonneg_left_direct advance across.1
  cases full
  · have y := outward_inside saved.vertical saved.keptCorner subEarly
    have x := outward_inside saved.horizontal saved.keptCorner lastInside
    have horizontal := (outward_bounds saved.horizontal saved.keptCorner y firstInside lastInside advance).1
    have vertical := (outward_bounds saved.vertical saved.keptCorner x subEarly subLate subForward).1
    have second := (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct subForward)
      (saved.radialFloor_pos .y).le).trans vertical
    exact (show (last - first) * saved.radialFloor .x = (last - first) * saved.radialFloor .x + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct horizontal second).trans_eq (by
        dsimp only [sectorValue, sectorPoint, fiberPoint, Axis.replace]
        ring1))
  · have y := outward_inside saved.vertical saved.keptCorner firstInside
    have x := outward_inside saved.horizontal saved.keptCorner subLate
    have horizontal := (outward_bounds saved.horizontal saved.keptCorner y subEarly subLate subForward).1
    have vertical := (outward_bounds saved.vertical saved.keptCorner x firstInside lastInside advance).1
    have firstPart := (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct subForward)
      (saved.radialFloor_pos .x).le).trans horizontal
    exact (show (last - first) * saved.radialFloor .y = 0 + (last - first) * saved.radialFloor .y by ring1).trans_le
      ((Arithmetic.add_le_add_direct firstPart vertical).trans_eq (by
        dsimp only [sectorValue, sectorPoint, fiberPoint, Axis.replace]
        ring1))

/-- A fixed radius moves monotonically between two original rays with a checked angular drift bound. -/
public theorem sectorValue_angular (full : Axis) {first last radius : Rational}
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (radial : 0 ≤ radius ∧ radius ≤ 1) (advance : first ≤ last) :
    0 ≤ saved.sectorValue full last radius - saved.sectorValue full first radius ∧
      saved.sectorValue full last radius - saved.sectorValue full first radius ≤
        (last - first) * saved.angularCeiling full := by
  have low := unit_mul firstInside radial
  have high := unit_mul lastInside radial
  have ordered := Arithmetic.mul_le_mul_of_nonneg_right_direct advance radial.1
  have width : last * radius - first * radius ≤ last - first :=
    (show last * radius - first * radius = (last - first) * radius by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct radial.2 (Arithmetic.sub_nonneg_direct advance)).trans_eq
        (Fraction.Field.mul_one_direct _))
  have payment := Arithmetic.mul_le_mul_of_nonneg_right_direct width (saved.angularCeiling_nonneg full)
  cases full
  · have x := outward_inside saved.horizontal saved.keptCorner radial
    have bounds := outward_bounds saved.vertical saved.keptCorner x low high ordered
    exact ⟨(Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct ordered) (saved.radialFloor_pos .y).le).trans
      bounds.1, bounds.2.trans payment⟩
  · have y := outward_inside saved.vertical saved.keptCorner radial
    have bounds := outward_bounds saved.horizontal saved.keptCorner y low high ordered
    exact ⟨(Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct ordered) (saved.radialFloor_pos .x).le).trans
      bounds.1, bounds.2.trans payment⟩

/-- A nondecreasing original radial coordinate has a nondecreasing original signed polynomial value. -/
private theorem sectorValue_mono (full : Axis) {fraction first last : Rational}
    (across : 0 ≤ fraction ∧ fraction ≤ 1) (firstInside : 0 ≤ first ∧ first ≤ 1)
    (lastInside : 0 ≤ last ∧ last ≤ 1) (advance : first ≤ last) :
    saved.sectorValue full fraction first ≤ saved.sectorValue full fraction last :=
  Arithmetic.le_of_sub_nonneg_direct
    ((Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct advance) (saved.radialFloor_pos full).le).trans
      (saved.sectorValue_growth full across firstInside lastInside advance))

/-- The original angular step pays only its retained transverse slope divided by the positive full radial floor. -/
public def angularMotion (full : Axis) (width : Rational) : Rational :=
  width * saved.angularCeiling full / saved.radialFloor full

/-- An angular step's paid original radial motion is nonnegative. -/
public theorem angularMotion_nonneg (full : Axis) {width : Rational} (nonnegative : 0 ≤ width) :
    0 ≤ saved.angularMotion full width :=
  Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct nonnegative (saved.angularCeiling_nonneg full))
    (saved.radialFloor_pos full).le

set_option genInjectivity false in
/-- A sector band retains the two actual original endpoint brackets on one original angular interval. -/
public structure SectorBand (full : Axis) (angular : Bounds) where
  /-- The retained angular cell starts inside the unit interval. -/
  firstAngle : 0 ≤ angular.lower
  /-- The retained angular cell finishes inside the unit interval. -/
  lastAngle : angular.upper ≤ 1
  /-- The actual original signed root bracket on the first endpoint ray. -/
  first : Bracket (saved.sectorValue full angular.lower) 0
  /-- The original first bracket's parameter stays inside the original radial interval. -/
  firstInside : 0 ≤ first.interval.lower ∧ first.interval.upper ≤ 1
  /-- The actual original signed root bracket on the last endpoint ray. -/
  last : Bracket (saved.sectorValue full angular.upper) 0
  /-- The original last bracket's parameter stays inside the original radial interval. -/
  lastInside : 0 ≤ last.interval.lower ∧ last.interval.upper ≤ 1

namespace SectorBand

variable {saved} {full : Axis} {angular : Bounds} (band : SectorBand saved full angular)

/-- The radial band is the exact hull of both actual retained endpoint enclosures. -/
@[expose] public def radial : Bounds := Interval.Arithmetic.hull band.first.interval band.last.interval

/-- The whole retained radial band is on the original contained radial segment. -/
public theorem radial_inside : 0 ≤ band.radial.lower ∧ band.radial.upper ≤ 1 :=
  ⟨Basic.le_min band.firstInside.1 band.lastInside.1, Basic.max_le band.firstInside.2 band.lastInside.2⟩

/-- The original angular band width is paid by both actual endpoint widths and its true polynomial drift. -/
public theorem radial_width_le :
    band.radial.width ≤ band.first.interval.width + band.last.interval.width +
      saved.angularMotion full angular.width := by
  let domain : Bounds := ⟨0, 1, by decide +kernel⟩
  have first : 0 ≤ angular.lower ∧ angular.lower ≤ 1 := ⟨band.firstAngle, angular.valid.trans band.lastAngle⟩
  have last : 0 ≤ angular.upper ∧ angular.upper ≤ 1 := ⟨band.firstAngle.trans angular.valid, band.lastAngle⟩
  have order := angular.valid
  have pay := Arithmetic.mul_nonneg_direct angular.width_nonneg (saved.angularCeiling_nonneg full)
  have drift (radius : Rational) (inside : domain.Contains radius) :
      Fraction.abs (saved.sectorValue full angular.upper radius - saved.sectorValue full angular.lower radius) ≤
        angular.width * saved.angularCeiling full := by
    have angularDrift := saved.sectorValue_angular full first last inside order
    rw [Bounds.Abs.abs_of_nonnegative angularDrift.1]
    exact angularDrift.2
  have crossed := Bracket.crossed_endpoints domain band.first band.last band.firstInside band.lastInside
    (saved.radialFloor_pos full) pay
    (fun loc finish advance => saved.sectorValue_growth full last loc finish advance) drift
  exact Bracket.hull_width_of_crossed _ _ (saved.angularMotion_nonneg full angular.width_nonneg) crossed.1 crossed.2

/-- Any ray in the displayed original angular cell inherits the whole exact radial bracket.

The lower hull endpoint is before the last original endpoint's lower
root tag, and the upper hull endpoint is after the first original upper
root tag. Actual angular monotonicity pays their signed comparisons.
-/
public def bracketAt {angle : Rational} (inside : angular.Contains angle) :
    Bracket (saved.sectorValue full angle) 0 := by
  have first : 0 ≤ angular.lower ∧ angular.lower ≤ 1 := ⟨band.firstAngle, angular.valid.trans band.lastAngle⟩
  have last : 0 ≤ angular.upper ∧ angular.upper ≤ 1 := ⟨band.firstAngle.trans angular.valid, band.lastAngle⟩
  have internal : 0 ≤ angle ∧ angle ≤ 1 := ⟨band.firstAngle.trans inside.1, inside.2.trans band.lastAngle⟩
  have lo : 0 ≤ band.radial.lower ∧ band.radial.lower ≤ 1 := ⟨band.radial_inside.1,
    band.radial.valid.trans band.radial_inside.2⟩
  have hi : 0 ≤ band.radial.upper ∧ band.radial.upper ≤ 1 :=
    ⟨band.radial_inside.1.trans band.radial.valid, band.radial_inside.2⟩
  have later : 0 ≤ band.last.interval.lower ∧ band.last.interval.lower ≤ 1 :=
    ⟨band.lastInside.1, band.last.interval.valid.trans band.lastInside.2⟩
  have earlier : 0 ≤ band.first.interval.upper ∧ band.first.interval.upper ≤ 1 :=
    ⟨band.firstInside.1.trans band.first.interval.valid, band.firstInside.2⟩
  have lowerMove := Arithmetic.le_of_sub_nonneg_direct (saved.sectorValue_angular full internal last lo inside.2).1
  have upperMove := Arithmetic.le_of_sub_nonneg_direct (saved.sectorValue_angular full first internal hi inside.1).1
  have lower := saved.sectorValue_mono full last lo later (Basic.min_le_right _ _)
  have upper := saved.sectorValue_mono full first earlier hi (Basic.le_max_left _ _)
  exact Bracket.ofInterval _ 0 band.radial
    (lowerMove.trans (lower.trans (band.last.lower_eq ▸ band.last.below)))
    ((band.first.upper_eq ▸ band.first.above).trans (upper.trans upperMove))

/-- The interior query uses literally the same retained radial hull. -/
public theorem bracketAt_interval {angle : Rational} (inside : angular.Contains angle) :
    (band.bracketAt inside).interval = band.radial := (rfl)

/-- Refining two actual portions of one interval leaves their common hull inside that same interval. -/
private theorem hull_refines {first last outer : Bounds} (lo : first.Refines outer) (hi : last.Refines outer) :
    (Interval.Arithmetic.hull first last).Refines outer :=
  ⟨Basic.le_min lo.1 hi.1, Basic.max_le lo.2 hi.2⟩

/-- The first original endpoint enclosure is retained in the same common angular band's hull. -/
private theorem first_refines : band.first.interval.Refines band.radial :=
  ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩

/-- The last original endpoint enclosure is retained in the same common angular band's hull. -/
private theorem last_refines : band.last.interval.Refines band.radial :=
  ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩

set_option genInjectivity false in
/-- Two angular children retain a single shared original middle bracket and both nested radial hulls. -/
public structure Split where
  /-- The actual first angular half. -/
  earlier : SectorBand saved full (leftHalf angular)
  /-- The actual second angular half. -/
  later : SectorBand saved full (rightHalf angular)
  /-- The actual common midpoint observations are the same retained bracket. -/
  shared : earlier.last = later.first
  /-- The first new radial hull stays in the original parent hull. -/
  earlierWithin : earlier.radial.Refines band.radial
  /-- The second new radial hull stays in the original parent hull. -/
  laterWithin : later.radial.Refines band.radial

/-- Split on the same actual middle ray while retaining the two supplied original outer anchor refinements.

The two outer endpoint brackets may come from a shared physical port
builder. The common middle query is taken from the proven parent radial
hull and bisected once, then the same resulting enclosure is used twice.
-/
public def splitUsing (first : Bracket (saved.sectorValue full angular.lower) 0)
    (firstWithin : first.interval.Refines band.first.interval)
    (last : Bracket (saved.sectorValue full angular.upper) 0)
    (lastWithin : last.interval.Refines band.last.interval) (steps : Nat) : Split band := by
  let atMiddle := band.bracketAt (angle := angularMidpoint angular) ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  let middle := Bracket.latest (atMiddle.refine steps)
  have shared : middle.interval.Refines band.radial := atMiddle.refine_latest_refines steps
  have firstBound : first.interval.Refines band.radial :=
    ⟨band.first_refines.1.trans firstWithin.1, firstWithin.2.trans band.first_refines.2⟩
  have lastBound : last.interval.Refines band.radial :=
    ⟨band.last_refines.1.trans lastWithin.1, lastWithin.2.trans band.last_refines.2⟩
  let earlier : SectorBand saved full (leftHalf angular) :=
    ⟨band.firstAngle, (midpoint_le_upper _).trans band.lastAngle,
      first, ⟨band.radial_inside.1.trans firstBound.1, firstBound.2.trans band.radial_inside.2⟩,
      middle, ⟨band.radial_inside.1.trans shared.1, shared.2.trans band.radial_inside.2⟩⟩
  let later : SectorBand saved full (rightHalf angular) :=
    ⟨band.firstAngle.trans (lower_le_midpoint _), band.lastAngle,
      middle, ⟨band.radial_inside.1.trans shared.1, shared.2.trans band.radial_inside.2⟩,
      last, ⟨band.radial_inside.1.trans lastBound.1, lastBound.2.trans band.radial_inside.2⟩⟩
  exact ⟨earlier, later, rfl, hull_refines firstBound shared, hull_refines shared lastBound⟩

/-- Splitting with supplied original endpoint refinements retains those exact nominal bracket data. -/
public theorem splitUsing_ends (first : Bracket (saved.sectorValue full angular.lower) 0)
    (firstWithin : first.interval.Refines band.first.interval)
    (last : Bracket (saved.sectorValue full angular.upper) 0)
    (lastWithin : last.interval.Refines band.last.interval) (steps : Nat) :
    let split := band.splitUsing first firstWithin last lastWithin steps
    split.earlier.first = first ∧ split.later.last = last := ⟨rfl, rfl⟩

/-- Each angular child uses the same finite bisection from its original contained endpoint bracket. -/
public def split (steps : Nat) : Split band :=
  band.splitUsing (Bracket.latest (band.first.refine steps)) (band.first.refine_latest_refines steps)
    (Bracket.latest (band.last.refine steps)) (band.last.refine_latest_refines steps) steps

/-- The additional endpoint bisections and the halved angle both pay the actual nested child hulls. -/
public theorem split_width (steps : Nat) :
    let divided := band.split steps
    let error := 2 * ((1 / 2 : Rational) ^ steps * band.radial.width) +
      saved.angularMotion full (angular.width / 2)
    divided.earlier.radial.width ≤ error ∧ divided.later.radial.width ≤ error := by
  let divided := band.split steps
  let factor := (1 / 2 : Rational) ^ steps
  have nonnegative : 0 ≤ factor := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have firstWidth : divided.earlier.first.interval.width ≤ factor * band.radial.width := by
    change (Bracket.latest (band.first.refine steps)).interval.width ≤ _
    rw [Bracket.refinement_width]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.sub_le_sub_direct band.first_refines.2 band.first_refines.1) nonnegative
  have lastWidth : divided.later.last.interval.width ≤ factor * band.radial.width := by
    change (Bracket.latest (band.last.refine steps)).interval.width ≤ _
    rw [Bracket.refinement_width]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.sub_le_sub_direct band.last_refines.2 band.last_refines.1) nonnegative
  have middleWidth : divided.earlier.last.interval.width = factor * band.radial.width := by
    let across : angular.Contains (angularMidpoint angular) := ⟨lower_le_midpoint _, midpoint_le_upper _⟩
    change (Bracket.latest ((band.bracketAt across).refine steps)).interval.width = _
    rw [Bracket.refinement_width, band.bracketAt_interval]
  have middleLast : divided.later.first.interval.width ≤ factor * band.radial.width :=
    ((congrArg (fun root => root.interval.width) divided.shared).symm.trans middleWidth).le
  constructor
  · have original := divided.earlier.radial_width_le
    rw [Interval.Bisection.leftHalf_width] at original
    exact (original.trans (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstWidth middleWidth.le)
      le_rfl)).trans_eq (by ring1)
  · have original := divided.later.radial_width_le
    rw [Interval.Bisection.rightHalf_width] at original
    exact (original.trans (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct middleLast lastWidth)
      le_rfl)).trans_eq (by ring1)

end SectorBand

/-- Read both actual original endpoint rays at the supplied finite depth. -/
public def readSectorBand (full : Axis) (angular : Bounds)
    (firstIn : 0 ≤ angular.lower) (lastIn : angular.upper ≤ 1) (steps : Nat) : SectorBand saved full angular :=
  let firstUnit := ⟨firstIn, angular.valid.trans lastIn⟩
  let lastUnit := ⟨firstIn.trans angular.valid, lastIn⟩
  ⟨firstIn, lastIn, saved.sectorBracket full firstUnit steps, saved.sectorBracket_within full firstUnit steps,
    saved.sectorBracket full lastUnit steps, saved.sectorBracket_within full lastUnit steps⟩

/-- Uniform original bisection spends exactly the dyadic width on the original ray. -/
public theorem sectorBracket_width (full : Axis) {fraction : Rational} (unit : 0 ≤ fraction ∧ fraction ≤ 1)
    (steps : Nat) : (saved.sectorBracket full unit steps).interval.width = (1 / 2 : Rational) ^ steps := by
  unfold sectorBracket
  rw [Bracket.refinement_width]
  have width : (saved.sectorInitial full unit).interval.width = 1 := by
    change (1 : Rational) - 0 = 1
    decide +kernel
  rw [width, Fraction.Field.mul_one_direct]

/-- Independently reading both actual endpoint rays gives a uniform angular and radial resolution bound. -/
public theorem readSectorBand_width_le (full : Axis) (angular : Bounds)
    (firstIn : 0 ≤ angular.lower) (lastIn : angular.upper ≤ 1) (steps : Nat) :
    (saved.readSectorBand full angular firstIn lastIn steps).radial.width ≤
      2 * (1 / 2 : Rational) ^ steps + saved.angularMotion full angular.width := by
  have actual := (saved.readSectorBand full angular firstIn lastIn steps).radial_width_le
  unfold readSectorBand at actual
  dsimp only at actual
  rw [saved.sectorBracket_width, saved.sectorBracket_width] at actual
  exact actual.trans_eq (by ring1)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactTurn
