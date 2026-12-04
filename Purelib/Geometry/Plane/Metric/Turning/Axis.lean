module

public import Purelib.Geometry.Plane.Metric.Turning
public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-! # Signed axis corners in a fixed diagonal rational metric -/

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Point.Affine (affineCombination)
open Point.Determinant (positionDeterminant)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature kernel)

public section

/-- Evaluate the actual affine ray segment's fixed Gram turning coefficient. -/
@[expose] def affineTurningForm (form : Gram Rational) (first last : Point Rational) (time : Rational) : Rational :=
  form.turningForm (affineCombination (1 - time) first time last) ⟨last.x - first.x, last.y - first.y⟩

/-- Read the original affine corner using its original clock and the shared rational quarter period.

The supplied Gram form and both original directed endpoint vectors remain
operands. The reading uses the actual original affine clock and the
retained Euclidean reference denominator in full-turn units.
-/
@[expose] def affineCornerReading (form : Gram Rational) (grid clock : Quadrature)
    (first last : Point Rational) : Rational :=
  Cell.taggedReading clock.cells (fun time => grid.density form.determinant * form.affineTurningForm first last time) /
    grid.fullTurnDenominator

/-- The signed vector along the selected original coordinate axis. -/
@[expose] def axisRay (vertical : Bool) (speed : Rational) : Point Rational :=
  match vertical with
  | false => ⟨speed, 0⟩
  | true => ⟨0, speed⟩

/-- The next original coordinate ray with the specified relative sign and common speed. -/
@[expose] def axisFollowingRay (verticalFirst sameSign : Bool) (speed : Rational) : Point Rational :=
  axisRay (!verticalFirst) (match sameSign with | false => -speed | true => speed)

/-- Read the orientation sign of consecutive axes whose original speeds have the specified relative sign. -/
@[expose] def axisTurnSign (verticalFirst sameSign : Bool) : Rational :=
  match verticalFirst, sameSign with
  | false, true | true, false => 1
  | false, false | true, true => -1

/-- An equal-speed axis corner reads the signed original quarter kernel or its reflected clock.

The form has horizontal coefficient one and vertical coefficient given by
its original determinant. The common speed may be any nonzero rational.
The Boolean choices retain both actual axis orders and turn signs.
-/
theorem affineTurningForm_axis (parameter speed time : Rational) (nonzero : speed ≠ 0)
    (verticalFirst sameSign : Bool) :
    let first := axisRay verticalFirst speed
    let last := axisFollowingRay verticalFirst sameSign speed
    let clock := match verticalFirst with | false => time | true => 1 - time
    (Gram.ofCoefficients 1 0 parameter).affineTurningForm first last time =
      axisTurnSign verticalFirst sameSign * kernel parameter clock := by
  let first := axisRay verticalFirst speed
  let last := axisFollowingRay verticalFirst sameSign speed
  let ray := affineCombination (1 - time) first time last
  let tangent : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  let form := Gram.ofCoefficients 1 0 parameter
  let clock := match verticalFirst with | false => time | true => 1 - time
  let sign := axisTurnSign verticalFirst sameSign
  have orientation : positionDeterminant ray tangent = speed ^ 2 * sign := by
    cases verticalFirst <;> cases sameSign <;>
      dsimp only [ray, tangent, first, last, axisRay, axisFollowingRay, axisTurnSign, affineCombination,
        positionDeterminant, sign, Bool.not] <;> ring1
  have quadrance : form.quadrance ray = speed ^ 2 * QuarterPeriod.norm parameter clock := by
    cases verticalFirst <;> cases sameSign <;>
      dsimp only [form, Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix, ray, first, last, axisRay,
        axisFollowingRay, affineCombination, QuarterPeriod.norm, clock, Bool.not] <;> ring1
  have speedSquare := (Arithmetic.exact_rational_sq_pos nonzero).ne'
  change positionDeterminant ray tangent / form.quadrance ray = sign * (QuarterPeriod.norm parameter clock)⁻¹
  rw [orientation, quadrance, Fraction.Field.mul_div_mul_left_direct _ _ _ speedSquare,
    Fraction.Field.div_eq_mul_inv_direct]

/-- A stage-independent bound for the rationally normalized signed axis-corner residual.

The first term pays the common period-square comparison. The second term
pays the exact endpoint correction of the reflected clock, where used.
-/
@[expose] def axisCornerScale (domain : Interval.Bounds) : Rational :=
  Quadrature.squareScale domain domain.lower + (domain.lower / 2)⁻¹ * domain.width

end

/-- The endpoint values of the original quarter kernel. -/
private theorem kernel_ends (parameter : Rational) : kernel parameter 0 = 1 ∧ kernel parameter 1 = parameter⁻¹ := by
  have first : QuarterPeriod.norm parameter 0 = 1 := by unfold QuarterPeriod.norm; ring1
  have last : QuarterPeriod.norm parameter 1 = parameter := by unfold QuarterPeriod.norm; ring1
  exact ⟨(congrArg Inv.inv first).trans (by decide +kernel), congrArg Inv.inv last⟩

/-- A reflected quarter uses the same grid with a signed endpoint correction. -/
private theorem axis_read_sub (grid : Quadrature) (parameter : Rational) :
    Cell.taggedReading grid.cells (fun time => kernel parameter (1 - time)) - grid.read parameter =
      (1 / 2 : Rational) ^ grid.depth * (parameter⁻¹ - 1) := by
  have actual := Cell.taggedReading_reflect_sub_eq QuarterPeriod.span grid.depth (kernel parameter)
  change Cell.taggedReading (Cell.dyadic QuarterPeriod.span grid.depth)
     (fun time => kernel parameter (0 + 1 - time)) -
      Cell.taggedReading (Cell.dyadic QuarterPeriod.span grid.depth) (kernel parameter) =
    (((1 : Rational) - 0) * (1 / 2 : Rational) ^ grid.depth) * (kernel parameter 1 - kernel parameter 0)
    at actual
  rw [Fraction.Field.zero_add, show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul,
    (kernel_ends parameter).1, (kernel_ends parameter).2] at actual
  rw [Quadrature.read, grid.cells_eq]
  exact actual

/-- Multiplying the reflected tag discrepancy by the actual density removes its reciprocal at positive determinant. -/
private theorem density_axis_read_sub (grid clock : Quadrature) {parameter : Rational}
    (positive : 0 < parameter) :
    grid.density parameter * (Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time)) -
      clock.read parameter) =
      (1 / 2 : Rational) ^ clock.depth * (grid.read parameter * (1 - parameter)) := by
  let reflected := Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time))
  let period := grid.read parameter
  let increment := (1 / 2 : Rational) ^ clock.depth
  change parameter * period * (reflected - clock.read parameter) = increment * (period * (1 - parameter))
  calc
    _ = (parameter * period) * (increment * (parameter⁻¹ - 1)) := by
      rw [show reflected - clock.read parameter = _ from axis_read_sub clock parameter]
    _ = increment * (period * (parameter * parameter⁻¹ - parameter)) := by ring1
    _ = _ := by rw [Fraction.Field.mul_inv_cancel parameter positive.ne']

/-- Every quarter observation is nonnegative and bounded by the inverse of its original kernel floor. -/
private theorem read_bounded (grid : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower)
    (containsOne : domain.Contains 1) {parameter : Rational} (inside : domain.Contains parameter) :
    0 ≤ grid.read parameter ∧ grid.read parameter ≤ (domain.lower / 2)⁻¹ := by
  have paid := grid.chain.taggedReading_bounds grid.ordered (kernel parameter)
    (fun cell _ => ⟨(QuarterPeriod.kernel_pos (positive.trans_le inside.1) cell.start).le,
      QuarterPeriod.kernel_le positive containsOne.1 inside.1 cell.start⟩)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  exact paid

/-- A parameter and the unit value in one retained interval differ by at most its width. -/
private theorem unit_sub_abs_le (domain : Interval.Bounds) (containsOne : domain.Contains 1)
    {parameter : Rational} (inside : domain.Contains parameter) :
    Fraction.abs (1 - parameter) ≤ domain.width := by
  change max (1 - parameter) (-(1 - parameter)) ≤ domain.upper - domain.lower
  apply Basic.max_le
  · exact Arithmetic.sub_le_sub_direct containsOne.2 inside.1
  · rw [show -(1 - parameter) = parameter - 1 by ring1]
    exact Arithmetic.sub_le_sub_direct inside.2 containsOne.1

/-- The positive unsigned corner is calibrated on either original axis clock. -/
private theorem weighted_axis_sub_le (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (containsOne : domain.Contains 1) {parameter : Rational}
    (inside : domain.Contains parameter) (verticalFirst : Bool) :
    let read := if verticalFirst then
      Cell.taggedReading grid.cells (fun time => kernel parameter (1 - time)) else grid.read parameter
    Fraction.abs (grid.density parameter * read - grid.read 1 ^ 2) ≤
      (1 / 2 : Rational) ^ grid.depth * axisCornerScale domain := by
  let reflected := Cell.taggedReading grid.cells (fun time => kernel parameter (1 - time))
  let period := grid.read parameter
  let increment := (1 / 2 : Rational) ^ grid.depth
  let scale := Quadrature.squareScale domain domain.lower
  let ceiling := (domain.lower / 2)⁻¹
  have power := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) grid.depth
  have width := Arithmetic.sub_nonneg_direct domain.valid
  have ceilingNonnegative := (Field.inv_pos_direct (Field.div_pos_direct positive
    (by decide +kernel : (0 : Rational) < 2))).le
  have square := grid.parameter_square_to_one_error domain positive containsOne inside
  cases verticalFirst with
  | false =>
      have original : grid.density parameter * grid.read parameter = parameter * grid.read parameter ^ 2 := by
        change parameter * period * period = parameter * period ^ 2
        ring1
      change Fraction.abs (grid.density parameter * grid.read parameter - grid.read 1 ^ 2) ≤
        increment * (scale + ceiling * domain.width)
      rw [original]
      apply square.trans
      apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ power
      exact (show scale = scale + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl scale) (Arithmetic.mul_nonneg_direct ceilingNonnegative width))
  | true =>
      change Fraction.abs (grid.density parameter * reflected - grid.read 1 ^ 2) ≤
        increment * (scale + ceiling * domain.width)
      have reflectedError := density_axis_read_sub grid grid (positive.trans_le inside.1)
      have reflectedRead : grid.density parameter * reflected - grid.read 1 ^ 2 =
          (parameter * period ^ 2 - grid.read 1 ^ 2) + increment * (period * (1 - parameter)) := by
        rw [← reflectedError]
        change parameter * period * reflected - grid.read 1 ^ 2 = _
        unfold Quadrature.density
        ring1
      have periodBounds := read_bounded grid domain positive containsOne inside
      have correction : Fraction.abs (increment * (period * (1 - parameter))) ≤
          increment * (ceiling * domain.width) := by
        rw [abs_mul_direct, abs_of_nonnegative power, abs_mul_direct, abs_of_nonnegative periodBounds.1]
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_direct periodBounds.2 (unit_sub_abs_le domain containsOne inside)
            (Arithmetic.abs_nonneg_direct _) ceilingNonnegative) power
      rw [reflectedRead]
      exact (abs_add_le_direct _ _).trans
        ((Arithmetic.add_le_add_direct square correction).trans_eq (by ring1))

/-- The retained tagged sum reads the signed actual axis clock with its endpoint speed cancelled. -/
private theorem axis_tagged_readback (grid clock : Quadrature) (parameter speed : Rational) (nonzero : speed ≠ 0)
    (verticalFirst sameSign : Bool) :
    let first := axisRay verticalFirst speed
    let last := axisFollowingRay verticalFirst sameSign speed
    let read := if verticalFirst then
      Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time)) else clock.read parameter
    (Gram.ofCoefficients 1 0 parameter).affineCornerReading grid clock first last =
      (axisTurnSign verticalFirst sameSign * (grid.density parameter * read)) / grid.fullTurnDenominator := by
  let form := Gram.ofCoefficients 1 0 parameter
  let first := axisRay verticalFirst speed
  let last := axisFollowingRay verticalFirst sameSign speed
  let sign := axisTurnSign verticalFirst sameSign
  let read (time : Rational) := kernel parameter (match verticalFirst with | false => time | true => 1 - time)
  have determinant : form.determinant = parameter := by
    rw [Gram.ofCoefficients_determinant]
    ring1
  have rewriteTags : Cell.taggedReading clock.cells
      (fun time => grid.density form.determinant * form.affineTurningForm first last time) =
      Cell.taggedReading clock.cells (fun time => (sign * grid.density parameter) * read time + 0) := by
    apply Cell.taggedReading_congr
    intro cell _
    rw [determinant, affineTurningForm_axis parameter speed cell.start nonzero verticalFirst sameSign]
    dsimp only [read, sign]
    ring1
  have zero : Cell.taggedReading clock.cells (fun _ => 0) = 0 := by
    have bounds := clock.chain.taggedReading_bounds clock.ordered (fun _ => 0)
      (fun _ _ => ⟨Basic.le_refl _, Basic.le_refl _⟩)
    rw [Fraction.Field.mul_zero_direct] at bounds
    exact Basic.le_antisymm _ _ bounds.2 bounds.1
  change Cell.taggedReading clock.cells _ / grid.fullTurnDenominator = _
  rw [rewriteTags, Cell.taggedReading_linear, zero, add_zero]
  have selected : Cell.taggedReading clock.cells read =
      (if verticalFirst then Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time))
        else clock.read parameter) := by
    cases verticalFirst <;> rfl
  rw [selected]
  apply congrArg (fun value : Rational => value / grid.fullTurnDenominator)
  ring1

/-- The actual Euclidean quarter square is one quarter of the full-turn denominator. -/
private theorem quarter_reference_normalized (grid : Quadrature) :
    grid.read 1 ^ 2 / grid.fullTurnDenominator = (1 : Rational) / 4 := by
  let reference := grid.read 1
  have positive := (by decide +kernel : (0 : Rational) < 1).trans_le grid.one_le_read_one
  have square := Arithmetic.pow_pos_direct positive 2
  change reference ^ 2 / (4 * reference ^ 2) = _
  calc
    _ = (reference ^ 2 * 1) / (reference ^ 2 * 4) :=
      congrArg₂ (fun first last : Rational => first / last) (by ring1) (by ring1)
    _ = _ := Fraction.Field.mul_div_mul_left_direct (reference ^ 2) 1 4 square.ne'

/-- Signed division by the actual Euclidean denominator transports a raw quarter error to full-turn units. -/
private theorem normalize_quarter_error (grid : Quadrature) (read sign budget : Rational)
    (absSign : Fraction.abs sign = 1) (raw : Fraction.abs (read - grid.read 1 ^ 2) ≤ budget) :
    Fraction.abs (sign * read / grid.fullTurnDenominator - sign / 4) ≤ budget / 4 := by
  let reference := grid.read 1
  let divisor := grid.fullTurnDenominator
  have divisorPositive := (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have calibrated := quarter_reference_normalized grid
  have scalar : sign * read / divisor - sign / 4 =
      (sign * (read - reference ^ 2)) * divisor⁻¹ := by
    have signQuarter : sign / 4 = sign * (reference ^ 2 / divisor) := by
      rw [calibrated, Fraction.Field.div_eq_mul_inv_direct sign 4, Fraction.Field.div_eq_mul_inv_direct 1 4,
        Fraction.Field.one_mul]
    rw [signQuarter, Fraction.Field.div_eq_mul_inv_direct (sign * read) divisor,
      Fraction.Field.div_eq_mul_inv_direct (reference ^ 2) divisor]
    ring1
  have bound : 0 ≤ budget := (Arithmetic.abs_nonneg_direct _).trans raw
  change Fraction.abs (sign * read / divisor - sign / 4) ≤ budget / 4
  rw [scalar, abs_mul_direct (sign * (read - reference ^ 2)), abs_mul_direct sign, absSign,
    Fraction.Field.one_mul, abs_of_nonnegative (Field.inv_pos_direct divisorPositive).le,
    Fraction.Field.div_eq_mul_inv_direct budget]
  exact Arithmetic.mul_le_mul_direct raw
    (Field.inv_le_inv_of_pos_direct (by decide +kernel) grid.four_le_fullTurnDenominator)
    (Field.inv_pos_direct divisorPositive).le bound

/-- Transport the original signed axis tag reading through its actual common period division. -/
private theorem normalize_axis_error (grid clock : Quadrature) (parameter speed : Rational) (nonzero : speed ≠ 0)
    (verticalFirst sameSign : Bool) (budget : Rational)
    (raw : Fraction.abs (grid.density parameter * (if verticalFirst then
      Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time)) else clock.read parameter) -
        grid.read 1 ^ 2) ≤ budget) :
    let first := axisRay verticalFirst speed
    let last := axisFollowingRay verticalFirst sameSign speed
    Fraction.abs ((Gram.ofCoefficients 1 0 parameter).affineCornerReading grid clock first last -
        axisTurnSign verticalFirst sameSign / 4) ≤ budget / 4 := by
  let read := if verticalFirst then Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time))
    else clock.read parameter
  let sign := axisTurnSign verticalFirst sameSign
  have absSign : Fraction.abs sign = 1 := by
    cases verticalFirst <;> cases sameSign <;> decide +kernel
  dsimp only
  rw [axis_tagged_readback grid clock parameter speed nonzero verticalFirst sameSign]
  change Fraction.abs (sign * (grid.density parameter * read) / grid.fullTurnDenominator - sign / 4) ≤ budget / 4
  exact normalize_quarter_error grid (grid.density parameter * read) sign budget absSign raw

/-- The actual signed equal-speed affine axis corner is within the finite common-grid quarter budget.

The result covers both axis orders and signs. It keeps the original
affine time tags, determinant weights, and Euclidean divisor. Its error
depends only on the retained determinant range and grid depth.
-/
public theorem affineCornerReading_axis_error_le (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (containsOne : domain.Contains 1) {parameter : Rational}
    (inside : domain.Contains parameter) (speed : Rational) (nonzero : speed ≠ 0)
    (verticalFirst sameSign : Bool) :
    let first := axisRay verticalFirst speed
    let last := axisFollowingRay verticalFirst sameSign speed
    Fraction.abs ((Gram.ofCoefficients 1 0 parameter).affineCornerReading grid grid first last -
        axisTurnSign verticalFirst sameSign / 4) ≤
      (1 / 2 : Rational) ^ grid.depth * axisCornerScale domain / 4 :=
  normalize_axis_error grid grid parameter speed nonzero verticalFirst sameSign
    ((1 / 2 : Rational) ^ grid.depth * axisCornerScale domain)
    (weighted_axis_sub_le grid domain positive containsOne inside verticalFirst)

/-- The two original grid depths separately pay period calibration, clock movement and endpoint reversal. -/
@[expose] public def axisCornerClockBudget (grid clock : Quadrature) (domain : Interval.Bounds) : Rational :=
  let periodWidth := (1 / 2 : Rational) ^ grid.depth
  let clockWidth := (1 / 2 : Rational) ^ clock.depth
  let ceiling := (domain.lower / 2)⁻¹
  periodWidth * Quadrature.squareScale domain domain.lower +
    (periodWidth + clockWidth) * (ceiling * Quadrature.densityTimeSlope domain.lower domain.upper) +
    clockWidth * (ceiling * domain.width)

/-- A common depth lower bound pays the two independently retained axis clocks. -/
public def axisCornerClockDepth (domain : Interval.Bounds) (tolerance : Rational) : Nat :=
  let ceiling := (domain.lower / 2)⁻¹
  let square := Quadrature.squareScale domain domain.lower
  let movement := ceiling * Quadrature.densityTimeSlope domain.lower domain.upper
  let reflection := ceiling * domain.width
  Depth.rateDepth (1 / 2) (square + (movement + movement) + reflection) tolerance

/-- Any independently refined clock pair after that common depth pays the original raw quarter allowance. -/
public theorem axisCornerClockBudget_paid (grid clock : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (tolerance : Rational) (requested : 0 < tolerance)
    (periodPaid : axisCornerClockDepth domain tolerance ≤ grid.depth)
    (clockPaid : axisCornerClockDepth domain tolerance ≤ clock.depth) :
    axisCornerClockBudget grid clock domain ≤ tolerance := by
  let ceiling := (domain.lower / 2)⁻¹
  let square := Quadrature.squareScale domain domain.lower
  let movement := ceiling * Quadrature.densityTimeSlope domain.lower domain.upper
  let reflection := ceiling * domain.width
  let rate := square + (movement + movement) + reflection
  let depth := axisCornerClockDepth domain tolerance
  let width := (1 / 2 : Rational) ^ depth
  have rateNonnegative {first last : Rational} (a : 0 ≤ first) (b : 0 ≤ last) : 0 ≤ first + last :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct a b)
  have ceilingNonnegative := (Field.inv_pos_direct (Field.div_pos_direct positive
    (by decide +kernel : (0 : Rational) < 2))).le
  have squareNonnegative := Quadrature.squareScale_nonnegative domain positive (Basic.le_refl _)
  have movementNonnegative : 0 ≤ movement := Arithmetic.mul_nonneg_direct ceilingNonnegative
    (Quadrature.densityTimeSlope_nonnegative (positive.le.trans domain.valid))
  have reflectionNonnegative : 0 ≤ reflection := Arithmetic.mul_nonneg_direct ceilingNonnegative
    (Arithmetic.sub_nonneg_direct domain.valid)
  have halfNonnegative : 0 ≤ (1 / 2 : Rational) := by decide +kernel
  have halfUnit : (1 / 2 : Rational) ≤ 1 := by decide +kernel
  have period := Depth.power_antitone halfNonnegative halfUnit periodPaid
  have clockBound := Depth.power_antitone halfNonnegative halfUnit clockPaid
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct period squareNonnegative
  have middle := Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.add_le_add_direct period clockBound)
    movementNonnegative
  have last := Arithmetic.mul_le_mul_of_nonneg_right_direct clockBound reflectionNonnegative
  have same : width * square + (width + width) * movement + width * reflection = width * rate := by
    dsimp only [rate]
    ring1
  have finite : width * rate ≤ tolerance :=
    Depth.rateDepth_sufficient halfNonnegative (by decide +kernel)
      (rateNonnegative (rateNonnegative squareNonnegative (rateNonnegative movementNonnegative movementNonnegative))
        reflectionNonnegative) requested
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first middle) last).trans (same.trans_le finite)

/-- Independently retained period and corner clocks pay their separate raw quarter errors. -/
private theorem weighted_axis_clock_sub_le (grid clock : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (containsOne : domain.Contains 1) {parameter : Rational}
    (inside : domain.Contains parameter) (verticalFirst : Bool) :
    let read := if verticalFirst then
      Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time)) else clock.read parameter
    Fraction.abs (grid.density parameter * read - grid.read 1 ^ 2) ≤ axisCornerClockBudget grid clock domain := by
  let periodWidth := (1 / 2 : Rational) ^ grid.depth
  let clockWidth := (1 / 2 : Rational) ^ clock.depth
  let ceiling := (domain.lower / 2)⁻¹
  let slope := Quadrature.densityTimeSlope domain.lower domain.upper
  let reflected := Cell.taggedReading clock.cells (fun time => kernel parameter (1 - time))
  let periodError := parameter * grid.read parameter ^ 2 - grid.read 1 ^ 2
  let clockError := grid.density parameter * (clock.read parameter - grid.read parameter)
  let reflection := clockWidth * (grid.read parameter * (1 - parameter))
  have period := grid.parameter_square_to_one_error domain positive containsOne inside
  have periodBounds := read_bounded grid domain positive containsOne inside
  have ceilingNonnegative := (Field.inv_pos_direct (Field.div_pos_direct positive
    (by decide +kernel : (0 : Rational) < 2))).le
  have clockWidthNonnegative := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) clock.depth
  have clockMagnitude : Fraction.abs clockError ≤ (periodWidth + clockWidth) * (ceiling * slope) := by
    have factor : clockError = grid.read parameter * (clock.density parameter - grid.density parameter) := by
      change parameter * grid.read parameter * (clock.read parameter - grid.read parameter) =
        grid.read parameter * (parameter * clock.read parameter - parameter * grid.read parameter)
      ring1
    rw [factor, abs_mul_direct, abs_of_nonnegative periodBounds.1]
    have movement := clock.density_depth_error grid positive containsOne.1 inside.1 inside.2
    have ordered : Fraction.abs (clock.density parameter - grid.density parameter) ≤ slope * (periodWidth + clockWidth)
      := movement.trans_eq (by change slope * (clockWidth + periodWidth) = _; ring1)
    exact (Arithmetic.mul_le_mul_direct periodBounds.2 ordered
      (Arithmetic.abs_nonneg_direct _) ceilingNonnegative).trans_eq (by ring1)
  have reflectedMagnitude : Fraction.abs reflection ≤ clockWidth * (ceiling * domain.width) := by
    change Fraction.abs (clockWidth * (grid.read parameter * (1 - parameter))) ≤ _
    rw [abs_mul_direct, abs_of_nonnegative clockWidthNonnegative, abs_mul_direct,
      abs_of_nonnegative periodBounds.1]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.mul_le_mul_direct periodBounds.2 (unit_sub_abs_le domain containsOne inside)
        (Arithmetic.abs_nonneg_direct _) ceilingNonnegative) clockWidthNonnegative
  have baseRead : grid.density parameter * clock.read parameter - grid.read 1 ^ 2 = periodError + clockError := by
    change parameter * grid.read parameter * clock.read parameter - grid.read 1 ^ 2 =
      parameter * grid.read parameter ^ 2 - grid.read 1 ^ 2 +
        parameter * grid.read parameter * (clock.read parameter - grid.read parameter)
    ring1
  cases verticalFirst with
  | false =>
      change Fraction.abs (grid.density parameter * clock.read parameter - grid.read 1 ^ 2) ≤ _
      rw [baseRead]
      have before := (abs_add_le_direct periodError clockError).trans
        (Arithmetic.add_le_add_direct period clockMagnitude)
      have spare := (Arithmetic.abs_nonneg_direct reflection).trans reflectedMagnitude
      let base := periodWidth * Quadrature.squareScale domain domain.lower + (periodWidth + clockWidth) *
        (ceiling * slope)
      have paid : base ≤ axisCornerClockBudget grid clock domain :=
        (show base = base + 0 by ring1).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl base) spare)
      exact before.trans paid
  | true =>
      change Fraction.abs (grid.density parameter * reflected - grid.read 1 ^ 2) ≤ _
      have reweight : grid.density parameter * reflected - grid.read 1 ^ 2 =
          (periodError + clockError) + reflection := by
        rw [← baseRead]
        have correction : reflection = grid.density parameter * (reflected - clock.read parameter) :=
          (density_axis_read_sub grid clock (positive.trans_le inside.1)).symm
        rw [correction]
        change grid.density parameter * reflected - grid.read 1 ^ 2 =
          grid.density parameter * clock.read parameter - grid.read 1 ^ 2 +
            grid.density parameter * (reflected - clock.read parameter)
        ring1
      rw [reweight]
      exact (abs_add_le_direct (periodError + clockError) reflection).trans
        (Arithmetic.add_le_add_direct ((abs_add_le_direct periodError clockError).trans
          (Arithmetic.add_le_add_direct period clockMagnitude)) reflectedMagnitude)

/-- The actual signed equal-speed axis corner is paid on independently retained period and corner clocks.

The first rate pays the common period square; the second pays the actual
movement of the clock's tags between grids. The final term pays the
reflected clock's signed endpoint correction. All terms depend on the
original determinant range and the two displayed grid depths.
-/
public theorem affineCornerReading_axis_clock_error_le (grid clock : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (containsOne : domain.Contains 1) {parameter : Rational}
    (inside : domain.Contains parameter) (speed : Rational) (nonzero : speed ≠ 0)
    (verticalFirst sameSign : Bool) :
    let first := axisRay verticalFirst speed
    let last := axisFollowingRay verticalFirst sameSign speed
    Fraction.abs ((Gram.ofCoefficients 1 0 parameter).affineCornerReading grid clock first last -
        axisTurnSign verticalFirst sameSign / 4) ≤
      axisCornerClockBudget grid clock domain / 4 :=
  normalize_axis_error grid clock parameter speed nonzero verticalFirst sameSign
    (axisCornerClockBudget grid clock domain)
    (weighted_axis_clock_sub_le grid clock domain positive containsOne inside verticalFirst)

/-- Choose a sufficient common grid depth for the original normalized axis-corner tolerance. -/
public def axisCornerDepth (domain : Interval.Bounds) (tolerance : Rational) : Nat :=
  Depth.rateDepth (1 / 2) (axisCornerScale domain / 4) tolerance

/-- A grid at or above the selected depth pays the original normalized axis-corner tolerance. -/
public theorem affineCornerReading_axis_paid (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (containsOne : domain.Contains 1) {parameter : Rational}
    (inside : domain.Contains parameter) (speed : Rational) (nonzero : speed ≠ 0)
    (verticalFirst sameSign : Bool) (tolerance : Rational) (requested : 0 < tolerance)
    (paid : axisCornerDepth domain tolerance ≤ grid.depth) :
    let first := axisRay verticalFirst speed
    let last := axisFollowingRay verticalFirst sameSign speed
    Fraction.abs ((Gram.ofCoefficients 1 0 parameter).affineCornerReading grid grid first last -
        axisTurnSign verticalFirst sameSign / 4) ≤ tolerance := by
  let scale := axisCornerScale domain
  have intervalWidth : 0 ≤ domain.width := Arithmetic.sub_nonneg_direct domain.valid
  have ceiling := Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2))
  have scaleNonnegative : 0 ≤ scale :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct
      (Quadrature.squareScale_nonnegative domain positive (Basic.le_refl _))
      (Arithmetic.mul_nonneg_direct ceiling.le intervalWidth))
  have width : 0 ≤ scale / 4 := Field.div_nonneg_direct scaleNonnegative (by decide +kernel)
  have bound := Depth.rateDepth_tail (by decide +kernel : (0 : Rational) ≤ 1 / 2) (by decide +kernel)
    width requested grid.depth paid
  have comparison := affineCornerReading_axis_error_le grid domain positive containsOne inside
    speed nonzero verticalFirst sameSign
  exact comparison.trans ((show (1 / 2 : Rational) ^ grid.depth * scale / 4 =
    (1 / 2 : Rational) ^ grid.depth * (scale / 4) by
      rw [Fraction.Field.div_eq_mul_inv_direct ((1 / 2 : Rational) ^ grid.depth * scale) 4,
        Fraction.Field.div_eq_mul_inv_direct scale 4]
      ring1).trans_le bound)

/-- Equal-speed Euclidean quarter corners read exactly their signed fraction on every common grid. -/
public theorem affineCornerReading_axis_unit (grid : Quadrature) (speed : Rational) (nonzero : speed ≠ 0)
    (verticalFirst sameSign : Bool) :
    let first := axisRay verticalFirst speed
    let last := axisFollowingRay verticalFirst sameSign speed
    (Gram.ofCoefficients 1 0 1).affineCornerReading grid grid first last = axisTurnSign verticalFirst sameSign / 4 := by
  dsimp only
  rw [axis_tagged_readback grid grid 1 speed nonzero verticalFirst sameSign]
  let reflected := Cell.taggedReading grid.cells (fun time => kernel 1 (1 - time))
  let sign := axisTurnSign verticalFirst sameSign
  have same : (if verticalFirst then reflected else grid.read 1) = grid.read 1 := by
    cases verticalFirst
    · rfl
    · change reflected = grid.read 1
      apply Cell.taggedReading_congr
      intro cell _
      have norms : QuarterPeriod.norm 1 (1 - cell.start) = QuarterPeriod.norm 1 cell.start := by
        unfold QuarterPeriod.norm
        ring1
      exact congrArg Inv.inv norms
  change sign * (grid.density 1 * (if verticalFirst then reflected else grid.read 1)) /
    grid.fullTurnDenominator = _
  rw [same]
  have raw : grid.density 1 * grid.read 1 = grid.read 1 ^ 2 := by
    change 1 * grid.read 1 * grid.read 1 = _
    ring1
  rw [raw]
  calc
    _ = sign * (grid.read 1 ^ 2 / grid.fullTurnDenominator) := by
      rw [Fraction.Field.div_eq_mul_inv_direct (sign * grid.read 1 ^ 2) grid.fullTurnDenominator,
        Fraction.Field.div_eq_mul_inv_direct (grid.read 1 ^ 2) grid.fullTurnDenominator]
      ring1
    _ = _ := by
      rw [quarter_reference_normalized grid, Fraction.Field.div_eq_mul_inv_direct 1 4,
        Fraction.Field.one_mul, Fraction.Field.div_eq_mul_inv_direct sign 4]

/-- A collinear affine direction clock has a zero alternating coefficient.

This is the arithmetic identity for the original rays. Geometric
regularity, when needed, is checked independently of this identity.
-/
public theorem affineTurningForm_collinear (form : Gram Rational) (first last : Point Rational)
    (collinear : positionDeterminant first last = 0) (time : Rational) :
    form.affineTurningForm first last time = 0 := by
  have numerator : positionDeterminant (affineCombination (1 - time) first time last)
      ⟨last.x - first.x, last.y - first.y⟩ = 0 := by
    calc
      _ = positionDeterminant first last := by
        dsimp only [positionDeterminant, affineCombination]
        ring1
      _ = _ := collinear
  unfold affineTurningForm turningForm
  rw [numerator, Fraction.Field.zero_div_direct]

/-- The original same-direction subdivision contributes zero to the affine corner observations. -/
public theorem affineCornerReading_collinear (form : Gram Rational) (grid clock : Quadrature)
    (first last : Point Rational) (collinear : positionDeterminant first last = 0) :
    form.affineCornerReading grid clock first last = 0 := by
  have zero : Cell.taggedReading clock.cells
      (fun time => grid.density form.determinant * form.affineTurningForm first last time) = 0 := by
    have bounds := clock.chain.taggedReading_bounds clock.ordered
      (fun time => grid.density form.determinant * form.affineTurningForm first last time)
      (fun cell _ => by
        rw [form.affineTurningForm_collinear first last collinear cell.start, Fraction.Field.mul_zero_direct]
        exact ⟨Basic.le_refl _, Basic.le_refl _⟩)
    rw [Fraction.Field.mul_zero_direct] at bounds
    exact Basic.le_antisymm _ _ bounds.2 bounds.1
  unfold affineCornerReading
  rw [zero, Fraction.Field.zero_div_direct]

end Purelib.Geometry.Plane.Metric.Gram
