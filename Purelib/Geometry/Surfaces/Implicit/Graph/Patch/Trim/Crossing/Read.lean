module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Retained trim observations on an original transverse slice of an implicit chart -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add add_contains scale scale_contains)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {fiber : Fiber box}

set_option genInjectivity false in
/-- An original transverse coordinate line with a checked strict trim slope on the graph.

The third physical coordinate comes from the original fiber. Both
equations and the graph's original height direction stay fixed.
-/
public structure Slice (patch : Patch equation box normal) (trim : Sparse Rational 3) (fiber : Fiber box) where
  /-- The requested varying coordinate is transverse to the original graph height. -/
  transverse : fiber.direction ≠ normal
  /-- The original ambient trim polynomial's coordinate secant intervals. -/
  ranges : SecantRanges trim box
  /-- The graph's corrected trim slope has a retained strict sign throughout the original chart box. -/
  orientation : StrictSign (patch.trimSlopeRange ranges fiber.direction)

namespace Slice

variable (slice : Slice patch trim fiber)

/-- Project the original transverse fiber at the retained clock to the graph's own base. -/
public def basePoint (_slice : Slice patch trim fiber) (time : Rational) : Point Rational :=
  patch.project (fiber.point time)

/-- A clock in the original transverse interval gives a base in the original graph. -/
public theorem base_inside (time : Rational) (inside : (box.axis fiber.direction).Contains time) :
    patch.Contains (slice.basePoint time) :=
  patch.project_inside (fiber.point_inside inside)

/-- Use the original graph height fiber above the projected original transverse clock. -/
public abbrev heightFiber (time : Rational) (inside : (box.axis fiber.direction).Contains time) : Fiber box :=
  patch.fiber (slice.basePoint time) (slice.base_inside time inside)

/-- The original height bracket on the same implicit graph fiber at the original transverse clock. -/
public abbrev HeightBracket (time : Rational) (inside : (box.axis fiber.direction).Contains time) :=
  Bracket ((patch.tests.secants normal).orientedEval (fiber := slice.heightFiber time inside) patch.orientation) 0

/-- A point on the original height fiber reads the original transverse coordinates. -/
public theorem height_transverse (time : Rational) (inside : (box.axis fiber.direction).Contains time)
    (height : Rational) (axis : Fin 3) (transverse : axis ≠ normal) :
    (slice.heightFiber time inside).point height axis = fiber.point time axis := by
  let graph := slice.heightFiber time inside
  exact (graph.point_transverse height axis transverse).trans
    ((graph.point_transverse (fiber.point time normal) axis transverse).symm.trans
      (patch.fiber_project_point (fiber.point_inside inside) axis))

/-- Multiply by this sign to make the original trimmed reading increasing on the selected axis. -/
@[expose] public def orientationFactor : Rational :=
  match slice.orientation with
  | .positive _ => 1
  | .negative _ => -1

/-- The orientation sign does not change the magnitude of an original trim reading. -/
private theorem abs_orientationFactor : Fraction.abs slice.orientationFactor = 1 := by
  unfold orientationFactor
  cases slice.orientation
  · exact (by decide +kernel : Fraction.abs (1 : Rational) = 1)
  · exact (by decide +kernel : Fraction.abs (-1 : Rational) = 1)

/-- The oriented exact graph slope retains the original positive secant floor. -/
private theorem slopeFloor {slope : Rational} (inside : (patch.trimSlopeRange slice.ranges fiber.direction).Contains
    slope) : slice.orientation.margin ≤ slice.orientationFactor * slope := by
  unfold orientationFactor
  cases slice.orientation with
  | positive positive =>
    rw [StrictSign.margin_positive positive]
    exact inside.1.trans_eq (Fraction.Field.one_mul _).symm
  | negative negative =>
    rw [StrictSign.margin_negative negative]
    change -(patch.trimSlopeRange slice.ranges fiber.direction).upper ≤ (-1) * slope
    exact (Arithmetic.neg_le_neg_direct inside.2).trans_eq (by ring1)

/-- The padding accounts for the original ambient height residual in a trim comparison. -/
@[expose] public def residualPadding (lower : Rational) : Rational :=
  Fraction.abs lower * (patch.trimResidualRange slice.ranges).magnitude

/-- The symmetric allowance of the original height residual on the retained trim interval. -/
@[expose] public def residualBand (lower : Rational) : Bounds :=
  let padding := slice.residualPadding lower
  let nonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct lower)
    (patch.trimResidualRange slice.ranges).magnitude_nonneg
  ⟨-padding, padding, ((Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel)).trans nonnegative⟩

/-- Add the retained normal residual allowance to both ends of the oriented trim interval. -/
@[expose] public def correctedRange (raw : Bounds) (lower : Rational) : Bounds :=
  add (scale slice.orientationFactor raw) (slice.residualBand lower)

set_option genInjectivity false in
/-- One actual finite two-polynomial observation at an original transverse clock.

The height bracket is the original graph's bracket at this same clock.
The trim range reads its whole height interval. The corrected range
also pays departure of the retained lower height from the zero level.
-/
public structure Reading (slice : Slice patch trim fiber) (time : Rational) where
  /-- The clock lies in the original varying coordinate interval. -/
  inside : (box.axis fiber.direction).Contains time
  /-- The depth used in the original height refinement. -/
  heightDepth : Nat
  /-- The original graph bracket returned at the retained clock and depth. -/
  height : slice.HeightBracket time inside
  /-- The bracket is the original graph refinement over this exact transverse clock. -/
  height_eq : height = Bracket.latest ((patch.bracket (slice.basePoint time)
    (slice.base_inside time inside)).refine heightDepth)
  /-- The original signed trim interval over the retained height segment. -/
  range : Bounds
  /-- The interval reads exactly the same original height segment. -/
  range_eq : range =
    (patch.trimOnHeightInterval trim (slice.basePoint time) (slice.base_inside time inside) height.interval).val
  /-- The stored oriented trim enclosure pays the original residual in the same comparison. -/
  corrected : Bounds
  /-- The correction uses the stored original trim interval and stored original lower height read. -/
  corrected_eq : corrected = slice.correctedRange range height.lowerValue

/-- Evaluate the original height bracket once, then read the trim on that retained height interval. -/
public def read (time : Rational) (inside : (box.axis fiber.direction).Contains time) (depth : Nat) :
    slice.Reading time :=
  let first := patch.bracket (slice.basePoint time) (slice.base_inside time inside)
  let height := Bracket.latest (first.refine depth)
  let range := (patch.trimOnHeightInterval trim (slice.basePoint time) (slice.base_inside time inside)
    height.interval).val
  ⟨inside, depth, height, rfl, range, rfl, slice.correctedRange range height.lowerValue, rfl⟩

/-- A common root lies in the original chart and has the fixed remaining transverse coordinate. -/
public abbrev JointRoot (_slice : Slice patch trim fiber) (point : Fin 3 → Rational) : Prop :=
  box.Contains point ∧ equation.eval point = 0 ∧ trim.eval point = 0 ∧
    ∀ other, other ≠ fiber.direction → other ≠ normal → point other = fiber.base other

namespace Reading

variable {slice : Slice patch trim fiber} {time : Rational} (saved : slice.Reading time)

/-- The actual physical sample is the original lower height above this original transverse clock. -/
public abbrev point : Fin 3 → Rational :=
  (slice.heightFiber time saved.inside).point saved.height.interval.lower

/-- The retained sample is an original in-chart point. -/
public theorem point_inside : box.Contains saved.point := by
  rw [show saved.point = (slice.heightFiber time saved.inside).point saved.height.interval.lower by rfl]
  rw [saved.height_eq]
  exact patch.sample_inside (slice.basePoint time) (slice.base_inside time saved.inside) saved.heightDepth

/-- The retained sample's varying transverse coordinate is its original clock. -/
public theorem point_clock : saved.point fiber.direction = time :=
  (slice.height_transverse time saved.inside saved.height.interval.lower fiber.direction slice.transverse).trans
    (fiber.point_direction time)

/-- The other original transverse coordinate remains fixed at its original fiber value. -/
public theorem point_other (axis : Fin 3) (offClock : axis ≠ fiber.direction) (offHeight : axis ≠ normal) :
    saved.point axis = fiber.base axis :=
  (slice.height_transverse time saved.inside saved.height.interval.lower axis offHeight).trans
    (fiber.point_transverse time axis offClock)

/-- The retained original trim interval contains the exact original trim reading at the sampled point. -/
public theorem trim_at_point : saved.range.Contains (trim.eval saved.point) := by
  rw [saved.range_eq]
  exact (patch.trimOnHeightInterval trim (slice.basePoint time) (slice.base_inside time saved.inside)
    saved.height.interval).property _ ⟨Basic.le_refl _, saved.height.interval.valid⟩

/-- The cached oriented lower height read has the original equation residual magnitude. -/
public theorem underlying_residual :
    Fraction.abs (equation.eval saved.point) = Fraction.abs saved.height.lowerValue := by
  rw [saved.height.lower_eq]
  have original (sign : StrictSign (patch.tests.secants normal).range) :
      Fraction.abs (equation.eval saved.point) = Fraction.abs ((patch.tests.secants normal).orientedEval
        (fiber := slice.heightFiber time saved.inside) sign saved.height.interval.lower) := by
    cases sign with
    | positive positive => rw [AxisSecants.orientedEval_positive]
    | negative negative => rw [AxisSecants.orientedEval_negative, abs_neg_direct]
  exact original patch.orientation

/-- The corrected original reading encloses every exact residual correction with the saved factor range. -/
private theorem correction_contains {factor : Rational}
    (inside : (patch.trimResidualRange slice.ranges).Contains factor) :
    saved.corrected.Contains (slice.orientationFactor * (trim.eval saved.point - equation.eval saved.point * factor)) :=
  by
  let product := slice.orientationFactor * -(equation.eval saved.point * factor)
  have checked : Fraction.abs product ≤ slice.residualPadding saved.height.lowerValue := by
    change Fraction.abs (slice.orientationFactor * -(equation.eval saved.point * factor)) ≤ _
    rw [abs_mul_direct, slice.abs_orientationFactor, Fraction.Field.one_mul, abs_neg_direct, abs_mul_direct,
      saved.underlying_residual]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Bounds.abs_le_magnitude inside)
      (Arithmetic.abs_nonneg_direct _)
  have lower : -(slice.residualPadding saved.height.lowerValue) ≤ product :=
    (Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans checked)).trans_eq (by ring1)
  have upper : product ≤ slice.residualPadding saved.height.lowerValue := (Basic.le_max_left _ _).trans checked
  rw [saved.corrected_eq]
  have collected := add_contains (scale slice.orientationFactor saved.range)
    (slice.residualBand saved.height.lowerValue)
    (scale_contains slice.orientationFactor saved.range saved.trim_at_point) ⟨lower, upper⟩
  exact (show slice.orientationFactor * trim.eval saved.point + product =
      slice.orientationFactor * (trim.eval saved.point - equation.eval saved.point * factor) by
    unfold product
    ring1) ▸ collected

/-- All original common roots satisfy an exact secant relation with this retained corrected reading. -/
private theorem rootFactor {root : Fin 3 → Rational} (joint : slice.JointRoot root) :
    ∃ slope value, slice.orientation.margin ≤ slope ∧ saved.corrected.Contains value ∧
      (root fiber.direction - time) * slope = -value := by
  obtain ⟨slope, residual, slopeInside, residualInside, related⟩ :=
    patch.trim_factors slice.ranges fiber.direction slice.transverse saved.point_inside joint.1
      (fun other offClock offHeight =>
        (saved.point_other other offClock offHeight).trans (joint.2.2.2 other offClock offHeight).symm)
  let value := slice.orientationFactor * (trim.eval saved.point - equation.eval saved.point * residual)
  refine ⟨slice.orientationFactor * slope, value, slice.slopeFloor slopeInside,
    saved.correction_contains residualInside, ?_⟩
  rw [joint.2.2.1, joint.2.1, saved.point_clock] at related
  have rearranged : (root fiber.direction - time) * slope =
      -(trim.eval saved.point - equation.eval saved.point * residual) := by
    calc
      _ = ((root fiber.direction - time) * slope + (0 - equation.eval saved.point) * residual) -
          (0 - equation.eval saved.point) * residual := by ring1
      _ = _ := by rw [← related]; ring1
  calc
    _ = slice.orientationFactor * ((root fiber.direction - time) * slope) := by ring1
    _ = _ := by rw [rearranged]; unfold value; ring1

/-- A negative corrected reading locates every original common root after the sampled transverse clock. -/
public theorem root_after_strict {root : Fin 3 → Rational} (joint : slice.JointRoot root)
    (negative : saved.corrected.upper < 0) : time < root fiber.direction := by
  obtain ⟨slope, value, floor, inside, read⟩ := saved.rootFactor joint
  have positive := slice.orientation.margin_pos.trans_le floor
  have sign := inside.2.trans_lt negative
  have reverse : 0 < -value := (show (0 : Rational) = -0 by decide +kernel).trans_lt
    (Arithmetic.neg_lt_neg_direct sign)
  have gap : root fiber.direction - time = -value / slope :=
    Fraction.Field.mul_right_cancel_of_ne positive.ne'
      (read.trans (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').symm)
  exact Arithmetic.lt_of_sub_pos_direct (gap.symm ▸ Field.div_pos_direct reverse positive)

/-- A negative corrected reading bounds every original common root from below in the transverse clock. -/
public theorem root_after {root : Fin 3 → Rational} (joint : slice.JointRoot root)
    (negative : saved.corrected.upper < 0) : time ≤ root fiber.direction :=
  (saved.root_after_strict joint negative).le

/-- A positive corrected reading locates every original common root strictly before the sampled clock. -/
public theorem root_before_strict {root : Fin 3 → Rational} (joint : slice.JointRoot root)
    (positive : 0 < saved.corrected.lower) : root fiber.direction < time := by
  obtain ⟨slope, value, floor, inside, read⟩ := saved.rootFactor joint
  have slopePositive := slice.orientation.margin_pos.trans_le floor
  have valuePositive := positive.trans_le inside.1
  have negative : -value < 0 := (Arithmetic.neg_lt_neg_direct valuePositive).trans_eq (by decide +kernel)
  apply Arithmetic.lt_of_sub_neg_direct
  apply Arithmetic.lt_of_not_ge_direct
  intro nonnegative
  have product := Arithmetic.mul_nonneg_direct nonnegative slopePositive.le
  rw [read] at product
  exact negative.2 product

/-- A positive corrected reading bounds every original common root from above in the transverse clock. -/
public theorem root_before {root : Fin 3 → Rational} (joint : slice.JointRoot root)
    (positive : 0 < saved.corrected.lower) : root fiber.direction ≤ time :=
  (saved.root_before_strict joint positive).le

/-- Even an ambiguous reading bounds the transverse distance to every original common root. -/
public theorem root_gap_le {root : Fin 3 → Rational} (joint : slice.JointRoot root) :
    Fraction.abs (root fiber.direction - time) ≤ saved.corrected.magnitude / slice.orientation.margin := by
  obtain ⟨slope, value, floor, inside, read⟩ := saved.rootFactor joint
  have slopePositive := slice.orientation.margin_pos.trans_le floor
  apply (Field.le_div_iff_pos slice.orientation.margin_pos).mpr
  calc
    _ ≤ Fraction.abs (root fiber.direction - time) * slope :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct floor (Arithmetic.abs_nonneg_direct _)
    _ = Fraction.abs ((root fiber.direction - time) * slope) := by
      rw [abs_mul_direct, abs_of_nonnegative slopePositive.le]
    _ = Fraction.abs value := by rw [read, abs_neg_direct]
    _ ≤ _ := Bounds.abs_le_magnitude inside

end Reading

end Slice

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
