module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Side
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Period
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The genuine jet of the graph-strip's retained quarter-period frame -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodFrame

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)
open Purelib.Integration.Partition renaming Interval → ClockInterval

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field}
variable {grid : QuarterPeriod.Quadrature} {quarter : Rational}

/-- The checked density's actual partial is the same quadrature's derivative times the original determinant partial.

The Euclidean calibration is constant in both coordinate directions.
Both the determinant and its partial read from the same metric differential.
-/
private theorem density_derivative_eval (saved : PeriodFrame checked metric grid quarter)
    {point : Point Rational} {admitted : metric.Admitted point} (data : Field.Differential metric point admitted)
    (direction : Fin 2) :
    (saved.density.derivative direction).eval (environment point) =
      quarter⁻¹ *
        ClockInterval.taggedReading grid.cells (QuarterPeriod.densityDerivative data.form.determinant) *
          data.determinantDerivative direction := by
  let connection := Connection.Expressions.ofPartials data.expressions
  have determinantDefined := connection.determinant_defined point admitted.1
  have determinantValue := connection.determinant_eval point admitted.1
  rw [connection.determinant_eq, ← data.form_eq] at determinantValue
  rw [connection.determinant_eq] at determinantDefined
  have positive := data.positive.2
  rw [← determinantValue] at positive
  have readings := grid.densityExpression_readings metric.determinant (environment point)
    determinantDefined positive direction
  rw [saved.density_eq, RationalFunction.derivative_eval_mul _ _ _ _
    (RationalFunction.defined_constant _ _) readings.1,
    RationalFunction.derivative_eval_constant, RationalFunction.eval_constant,
    readings.2.2, determinantValue, data.determinant_derivative direction]
  ring1

/-- The same selected grid bounds the longitudinal derivative defect of the actual period density.

The velocity and determinant partials are evaluated at the same original
point. A lower bound for the determinant selects the retained scalar
period-law bound independently of the frame program.
-/
public theorem densityAlong_error_le (saved : PeriodFrame checked metric grid quarter)
    {point : Point Rational} (inside : strip.Contains point) {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) (velocity : Point Rational)
    {lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1) (floor : lower ≤ data.form.determinant) :
    let parameter := data.form.determinant
    let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    let scale := saved.density.eval (environment point)
    let scaleTangent := velocity.x * (saved.density.derivative 0).eval (environment point) +
      velocity.y * (saved.density.derivative 1).eval (environment point)
    Fraction.abs (scaleTangent - scale * (parameterTangent / (2 * parameter))) ≤
      Fraction.abs (quarter⁻¹ * parameterTangent / 2) *
        ((1 / 2 : Rational) ^ grid.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter))) := by
  dsimp only
  rw [saved.density_derivative_eval data 0, saved.density_derivative_eval data 1,
    saved.density_eval point inside, ← data.form_eq, Fraction.Field.div_eq_mul_inv_direct]
  let parameter := data.form.determinant
  let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let slope := ClockInterval.taggedReading grid.cells (QuarterPeriod.densityDerivative parameter)
  have combine :
      velocity.x * (quarter⁻¹ * slope * data.determinantDerivative 0) +
        velocity.y * (quarter⁻¹ * slope * data.determinantDerivative 1) = quarter⁻¹ * slope * speed := by
    dsimp only [speed]
    ring1
  rw [combine, show grid.density parameter * quarter⁻¹ = quarter⁻¹ * grid.density parameter by ring1]
  exact grid.derivativeRatio_error_le (positive.trans_le floor) quarter⁻¹ speed
    (grid.parameter_law_error positive unit floor)

/-- The stage-independent coefficient budget for an original side's determinant speed and angular bounds. -/
public def sideComparisonBudget (domain : Interval.Bounds) (speedUpper angularUpper : Rational) : Rational :=
  let lawScale := (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * domain.upper)
  let squareScale := QuarterPeriod.Quadrature.squareScale domain domain.lower
  (speedUpper * lawScale + angularUpper * (domain.upper * squareScale)) / calibratedScaleFloor domain

/-- The coefficient budget uses the uniform determinant-law rates and calibrated scale floor. -/
public theorem sideComparisonBudget_eq (domain : Interval.Bounds) (speedUpper angularUpper : Rational) :
    let lawScale := (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * domain.upper)
    let squareScale := QuarterPeriod.Quadrature.squareScale domain domain.lower
    sideComparisonBudget domain speedUpper angularUpper =
      (speedUpper * lawScale + angularUpper * (domain.upper * squareScale)) / calibratedScaleFloor domain := by
  unfold sideComparisonBudget
  rfl

/-- The original determinant speed and unweighted angular magnitude pay the retained framed side.

The independent quarter grid supplies both scalar defects. Only the
original coefficients and the positive scale floor enter the bound.
-/
public theorem side_turningCoefficient_error_le
    (saved : PeriodFrame checked metric grid (grid.read 1)) {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Boundary.Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (speedUpper angularUpper : Rational) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    let point := (Boundary.image chart side).eval ⟨time, 0⟩
    let velocity := (saved.frame.sides side).chartPoint time
    let speed := velocity.x * (metric.determinant.derivative 0).eval (environment point) +
      velocity.y * (metric.determinant.derivative 1).eval (environment point)
    let native := (Boundary.ofSlab checked.uncut checked.uncutCell).get side
    let unweighted := native.angularCoefficient (saved.frame.sides side).differential connection (fun _ => 1) time
    let original := native.angularCoefficient (saved.frame.sides side).differential connection
      (fun value => grid.density value / grid.read 1) time
    Fraction.abs speed ≤ speedUpper →
    Fraction.abs unweighted ≤ angularUpper →
    Fraction.abs (((saved.frame.frame.get (.inl side)).direction.turningCoefficient 1 time).re - original) ≤
      (1 / 2 : Rational) ^ grid.depth * sideComparisonBudget domain speedUpper angularUpper := by
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let point := (Boundary.image chart side).eval ⟨time, 0⟩
  let regular := whole.regularAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  let expressions := Purelib.Geometry.Plane.Point.RationalMap.Expressions.ofMap chart.forward
  have inside := checked.uncut_contains point (Boundary.Side.image_mem regular time lower upper)
  have admitted := saved.bounds.admitted point inside
  let data := Field.Differential.ofPoint partials point admitted
  let parameter := data.form.determinant
  let velocity := (saved.frame.sides side).chartPoint time
  let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let raw := (Boundary.ofSlab whole only).get side
  let unweighted := raw.angularCoefficient (saved.frame.sides side).differential connection (fun _ => 1) time
  let original := raw.angularCoefficient (saved.frame.sides side).differential connection
    (fun value => grid.density value / grid.read 1) time
  let scale := saved.density.eval (environment point)
  let step := (1 / 2 : Rational) ^ grid.depth
  let lawScale := (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * domain.upper)
  let squareScale := QuarterPeriod.Quadrature.squareScale domain domain.lower
  let derivativeCost := step * (speedUpper * lawScale)
  let squareCost := step * (domain.upper * squareScale)
  dsimp only
  intro speedBound angleBound
  rw [data.determinant_derivative 0, data.determinant_derivative 1] at speedBound
  change Fraction.abs speed ≤ speedUpper at speedBound
  change Fraction.abs unweighted ≤ angularUpper at angleBound
  have localBounds : domain.Contains parameter := covered point inside
  have scaleOriginal : scale = grid.density parameter / grid.read 1 := saved.density_eval point inside
  have calibrated := calibratedScale_bounds grid domain domainPositive containsOne localBounds
  have scaleFloor : calibratedScaleFloor domain ≤ scale := scaleOriginal.symm ▸ calibrated.2.1
  have scalePositive := calibrated.1.trans_le scaleFloor
  have stepNonnegative : 0 ≤ step := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have speedNonnegative := (Arithmetic.abs_nonneg_direct speed).trans speedBound
  have upperPositive := data.positive.2.trans_le localBounds.2
  have originalLawPositive : 0 ≤ 5 + 3 * parameter :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) data.positive.2.le) |>.le
  have lawBound :
      (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter) ≤ lawScale :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct localBounds.2 (by decide +kernel)))
      (Arithmetic.sq_nonneg_direct _)
  have euclideanPositive : 0 < grid.read 1 :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  have normalization : Fraction.abs ((grid.read 1)⁻¹ * speed / 2) ≤ speedUpper := by
    have reciprocal := Field.inv_le_inv_of_pos_direct (show (0 : Rational) < 1 by decide +kernel)
      grid.one_le_read_one
    rw [show (1 : Rational)⁻¹ = 1 by decide +kernel] at reciprocal
    have inversePositive := Field.inv_pos_direct euclideanPositive
    rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct,
      abs_of_nonnegative inversePositive.le,
      show Fraction.abs ((2 : Rational)⁻¹) = (2 : Rational)⁻¹ by decide +kernel]
    have first := Arithmetic.mul_le_mul_direct reciprocal speedBound
      (Arithmetic.abs_nonneg_direct _) (by decide +kernel)
    exact (Arithmetic.mul_le_mul_direct first (show (2 : Rational)⁻¹ ≤ 1 by decide +kernel)
      (by decide +kernel) (Arithmetic.mul_nonneg_direct (by decide +kernel) speedNonnegative)).trans_eq (by ring1)
  have jet := saved.densityAlong_error_le inside data velocity domainPositive containsOne.1 localBounds.1
  have jetBudget : Fraction.abs ((grid.read 1)⁻¹ * speed / 2) *
      (step * ((domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter))) ≤ derivativeCost :=
    (Arithmetic.mul_le_mul_direct normalization
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lawBound stepNonnegative)
      (Arithmetic.mul_nonneg_direct stepNonnegative
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) originalLawPositive))
      speedNonnegative).trans_eq (by dsimp only [derivativeCost]; ring1)
  have square := grid.calibrated_density_square_error data.positive.2.le
    (grid.parameter_square_to_one_error domain domainPositive containsOne localBounds)
  change Fraction.abs ((grid.density parameter / grid.read 1) ^ 2 - parameter) ≤
    parameter * (step * squareScale) at square
  rw [← scaleOriginal, show scale ^ 2 = scale * scale by ring1] at square
  have squareNonnegative := QuarterPeriod.Quadrature.squareScale_nonnegative domain domainPositive (Basic.le_refl _)
  have squaredBudget : Fraction.abs (scale * scale - parameter) ≤ squareCost :=
    square.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct localBounds.2
      (Arithmetic.mul_nonneg_direct stepNonnegative squareNonnegative)).trans_eq (by dsimp only [squareCost]; ring1))
  have error := saved.frame.frame.side_angularRelativeError_le connection
    (fun value => grid.density value / grid.read 1) regular proper expressions side time lower upper
    admitted (saved.defined point inside) derivativeCost squareCost scaleOriginal.symm scalePositive
    (jet.trans jetBudget) squaredBudget
  change Fraction.abs (((saved.frame.frame.get (.inl side)).direction.turningCoefficient 1 time).re - original) ≤ _
  refine error.trans ?_
  change (derivativeCost + Fraction.abs unweighted * squareCost) / scale ≤
    step * ((speedUpper * lawScale + angularUpper * (domain.upper * squareScale)) / calibratedScaleFloor domain)
  have numerator := Arithmetic.add_le_add_direct (Basic.le_refl derivativeCost)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct angleBound
      ((Arithmetic.abs_nonneg_direct _).trans squaredBudget))
  have paid : 0 ≤ derivativeCost + Fraction.abs unweighted * squareCost :=
    (show (0 : Rational) = 0 + 0 from (Fraction.Field.zero_add 0).symm).trans_le
      (Arithmetic.add_le_add_direct
        ((Arithmetic.abs_nonneg_direct _).trans (jet.trans jetBudget))
        (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _)
          ((Arithmetic.abs_nonneg_direct _).trans squaredBudget)))
  have weight := Arithmetic.mul_le_mul_of_nonneg_right_direct numerator
    (Field.inv_pos_direct calibrated.1).le
  refine (Field.div_le_div_of_nonneg_left_direct paid calibrated.1 scaleFloor).trans ?_
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  exact weight.trans_eq (by dsimp only [derivativeCost, squareCost]; ring1)

/-- Compare one original side's actual raw density tags with its framed tags on the same unit clock.

The raw original reading uses the literal quarter density. Dividing its
whole tagged sum by the retained Euclidean quarter agrees with applying
that same normalization to the original coefficient at every tag.
-/
public theorem side_tagged_raw_error_le (saved : PeriodFrame checked metric grid (grid.read 1))
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Boundary.Index) {cells : List ClockInterval} (chain : ClockInterval.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1)
    (speedUpper angularUpper : Rational) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    let native := (Boundary.ofSlab checked.uncut checked.uncutCell).get side
    let prepared := saved.frame.sides side
    let original := native.angularCoefficient prepared.differential connection grid.density
    let framed := fun time => ((saved.frame.frame.get (.inl side)).direction.turningCoefficient 1 time).re
    (∀ time, 0 ≤ time → time ≤ 1 →
      let point := (Boundary.image chart side).eval ⟨time, 0⟩
      let velocity := prepared.chartPoint time
      let speed := velocity.x * (metric.determinant.derivative 0).eval (environment point) +
        velocity.y * (metric.determinant.derivative 1).eval (environment point)
      Fraction.abs speed ≤ speedUpper ∧
        Fraction.abs (native.angularCoefficient prepared.differential connection (fun _ => 1) time) ≤ angularUpper) →
    Fraction.abs (ClockInterval.taggedReading cells framed - ClockInterval.taggedReading cells original / grid.read 1) ≤
      (1 / 2 : Rational) ^ grid.depth * sideComparisonBudget domain speedUpper angularUpper := by
  let native := (Boundary.ofSlab checked.uncut checked.uncutCell).get side
  let prepared := saved.frame.sides side
  let original := native.angularCoefficient prepared.differential connection grid.density
  let normalized := native.angularCoefficient prepared.differential connection
    (fun value => grid.density value / grid.read 1)
  let framed := fun time => ((saved.frame.frame.get (.inl side)).direction.turningCoefficient 1 time).re
  let budget := (1 / 2 : Rational) ^ grid.depth * sideComparisonBudget domain speedUpper angularUpper
  dsimp only
  intro localPaid
  have tags (cell : ClockInterval) (belongs : cell ∈ cells) :
      Fraction.abs (framed cell.start - normalized cell.start) ≤ budget := by
    have inside := contained cell belongs
    have actual := localPaid cell.start inside.1 (inside.2.1.trans inside.2.2)
    exact saved.side_turningCoefficient_error_le connection domain domainPositive containsOne covered side
      cell.start inside.1 (inside.2.1.trans inside.2.2) speedUpper angularUpper actual.1 actual.2
  have sumPaid := chain.weightedReading_sub_le (fun cell member => (contained cell member).2.1)
    (fun cell => framed cell.start) (fun cell => normalized cell.start) tags
  change Fraction.abs (ClockInterval.taggedReading cells framed - ClockInterval.taggedReading cells normalized) ≤
    (1 - 0) * budget at sumPaid
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at sumPaid
  have value (time : Rational) : normalized time = original time / grid.read 1 := by
    dsimp only [normalized, original, Boundary.Side.angularCoefficient, Boundary.Side.geodesicCoefficient,
      Boundary.Side.connectionCoefficient, Connection.Geodesic.weightedTurningCoefficient,
      Connection.Geodesic.weightedConnectionCoefficient]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have divided := (ClockInterval.taggedReading_congr cells (fun cell _ => value cell.start)).trans
    (ClockInterval.taggedReading_div cells original (grid.read 1))
  rw [divided] at sumPaid
  exact sumPaid

/-- The original derivative and square errors pay both stage-scaled coefficient allowances. -/
private theorem scaleDefects_le (grid : Quadrature) (domain : Interval.Bounds) {d : Rational}
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1) (inside : domain.Contains d)
    (scale speed scaleTangent speedUpper : Rational)
    (scaleOriginal : scale = grid.density d / grid.read 1)
    (speedBound : Fraction.abs speed ≤ speedUpper)
    (derivativeRead : Fraction.abs (scaleTangent - scale * (speed / (2 * d))) ≤
      Fraction.abs ((grid.read 1)⁻¹ * speed / 2) *
        ((1 / 2 : Rational) ^ grid.depth * ((domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * d)))) :
    let step := (1 / 2 : Rational) ^ grid.depth
    let law := (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * domain.upper)
    let square := Quadrature.squareScale domain domain.lower
    Fraction.abs (scaleTangent - scale * (speed / (2 * d))) ≤ step * (speedUpper * law) ∧
      Fraction.abs (scale * scale - d) ≤ step * (domain.upper * square) := by
  let step := (1 / 2 : Rational) ^ grid.depth
  let law := (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * domain.upper)
  let square := Quadrature.squareScale domain domain.lower
  let derivativeCost := step * (speedUpper * law)
  let squareCost := step * (domain.upper * square)
  have stepNonnegative : 0 ≤ step := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have speedNonnegative := (Arithmetic.abs_nonneg_direct speed).trans speedBound
  have lawBound : (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * d) ≤ law :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (by decide +kernel)))
      (Arithmetic.sq_nonneg_direct _)
  have lawNonnegative : 0 ≤ 5 + 3 * d :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (domainPositive.trans_le inside.1).le)).le
  have normalization : Fraction.abs ((grid.read 1)⁻¹ * speed / 2) ≤ speedUpper := by
    have unitPositive : (0 : Rational) < 1 := by decide +kernel
    have inversePositive := Field.inv_pos_direct (unitPositive.trans_le grid.one_le_read_one)
    have invUpper := (Field.inv_le_inv_of_pos_direct unitPositive grid.one_le_read_one).trans_eq
      (show (1 : Rational)⁻¹ = 1 by decide +kernel)
    rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct,
      abs_of_nonnegative inversePositive.le,
      show Fraction.abs ((2 : Rational)⁻¹) = (2 : Rational)⁻¹ by decide +kernel]
    have first := Arithmetic.mul_le_mul_direct invUpper speedBound
      (Arithmetic.abs_nonneg_direct _) (by decide +kernel)
    exact (Arithmetic.mul_le_mul_direct first (show (2 : Rational)⁻¹ ≤ 1 by decide +kernel)
      (by decide +kernel) (Arithmetic.mul_nonneg_direct (by decide +kernel) speedNonnegative)).trans_eq (by ring1)
  have derivativeBound : Fraction.abs (scaleTangent - scale * (speed / (2 * d))) ≤ derivativeCost :=
    derivativeRead.trans
      ((Arithmetic.mul_le_mul_direct normalization
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lawBound stepNonnegative)
      (Arithmetic.mul_nonneg_direct stepNonnegative
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) lawNonnegative))
      speedNonnegative).trans_eq (by
        dsimp only [derivativeCost]
        ring1))
  have squaredRead := grid.calibrated_density_square_error (domainPositive.trans_le inside.1).le
    (grid.parameter_square_to_one_error domain domainPositive containsOne inside)
  change Fraction.abs ((grid.density d / grid.read 1) ^ 2 - d) ≤ d * (step * square) at squaredRead
  rw [← scaleOriginal, show scale ^ 2 = scale * scale by ring1] at squaredRead
  have squareNonnegative := Quadrature.squareScale_nonnegative domain domainPositive (Basic.le_refl _)
  have squareBound : Fraction.abs (scale * scale - d) ≤ squareCost :=
    squaredRead.trans
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2
      (Arithmetic.mul_nonneg_direct stepNonnegative squareNonnegative)).trans_eq (by
        dsimp only [squareCost]
        ring1))
  exact ⟨derivativeBound, squareBound⟩

/-- Replace the measured coefficients and positive scale by the same uniform payment. -/
private theorem relative_error_budget (scale floor native angularUpper step law squareUpper speedUpper : Rational)
    (floorPositive : 0 < floor) (scaleFloor : floor ≤ scale)
    (angleBound : Fraction.abs native ≤ angularUpper)
    (derivativeNonnegative : 0 ≤ step * (speedUpper * law))
    (squareNonnegative : 0 ≤ step * squareUpper) :
    (step * (speedUpper * law) + Fraction.abs native * (step * squareUpper)) / scale ≤
      step * ((speedUpper * law + angularUpper * squareUpper) / floor) := by
  let derivativeCost := step * (speedUpper * law)
  let squareCost := step * squareUpper
  have sum := Arithmetic.add_le_add_direct (Basic.le_refl derivativeCost)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct angleBound squareNonnegative)
  have numeratorNonnegative : 0 ≤ derivativeCost + Fraction.abs native * squareCost :=
    (Fraction.Field.zero_add (0 : Rational)).symm.trans_le
      (Arithmetic.add_le_add_direct derivativeNonnegative
        (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) squareNonnegative))
  have resized := Field.div_le_div_of_nonneg_left_direct numeratorNonnegative floorPositive scaleFloor
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct sum (Field.inv_pos_direct floorPositive).le
  refine resized.trans ?_
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  exact paid.trans_eq (by
    dsimp only [derivativeCost, squareCost]
    ring1)

/-- Bound the normalized ordinary turning coefficient of an actual variable-parameter jet.

A calibrated vertical scale and its genuine derivative use the same
quarter grid. The original parameter speed and native turning magnitude
give the same rational budget as for prepared sides.
-/
public theorem calibratedEta_error_le (grid : Quadrature) (domain : Interval.Bounds)
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1) {parameter : Rational}
    (inside : domain.Contains parameter) (position tangent : Pair Rational parameter) (nonzero : position ≠ 0)
    (speed scaleTangent speedUpper angularUpper : Rational)
    (speedBound : Fraction.abs speed ≤ speedUpper)
    (angleBound : Fraction.abs (Differential.VariableParameter.eta position tangent speed) ≤ angularUpper)
    (derivativeRead :
      Fraction.abs (scaleTangent - (grid.density parameter / grid.read 1) * (speed / (2 * parameter))) ≤
        Fraction.abs ((grid.read 1)⁻¹ * speed / 2) *
          ((1 / 2 : Rational) ^ grid.depth * ((domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter)))) :
    let scale := grid.density parameter / grid.read 1
    let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
    let imageTangent : Pair Rational 1 := ⟨tangent.re, scale * tangent.im + scaleTangent * position.im⟩
    Fraction.abs (Differential.eta image imageTangent -
      scale * Differential.VariableParameter.eta position tangent speed) ≤
        (1 / 2 : Rational) ^ grid.depth * sideComparisonBudget domain speedUpper angularUpper := by
  let scale := grid.density parameter / grid.read 1
  let step := (1 / 2 : Rational) ^ grid.depth
  let law := (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * domain.upper)
  let square := Quadrature.squareScale domain domain.lower
  let derivativeCost := step * (speedUpper * law)
  let squareCost := step * (domain.upper * square)
  let original := Differential.VariableParameter.eta position tangent speed
  have calibrated := calibratedScale_bounds grid domain domainPositive containsOne inside
  have defects := scaleDefects_le grid domain domainPositive containsOne inside scale speed scaleTangent speedUpper
    rfl speedBound derivativeRead
  have relative := Differential.VariableParameter.verticalScale_relativeError_le
    (domainPositive.trans_le inside.1) position tangent nonzero speed scale scaleTangent
    (calibrated.1.trans_le calibrated.2.1) derivativeCost squareCost defects.1 defects.2
  refine relative.trans ?_
  rw [sideComparisonBudget_eq]
  exact relative_error_budget scale (calibratedScaleFloor domain) original angularUpper step law
    (domain.upper * square) speedUpper calibrated.1 calibrated.2.1 angleBound
    ((Arithmetic.abs_nonneg_direct _).trans defects.1) ((Arithmetic.abs_nonneg_direct _).trans defects.2)

/-- Bound the period calibration at the original two jets of any rational curve.

The Euclidean observation is the displayed coframe on the same
original physical position and jets. The determinant speed and original
native angular rate give one uniform dyadic period budget.
-/
public theorem calibratedCurve_error_le {selected : Field} {partials : Field.Expressions selected}
    {curve : RationalCurve} (firstJet : curve.Differential) (secondJet : firstJet.tangentCurve.Differential)
    (connection : Connection.Expressions selected partials) (grid : Quadrature)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (time : Rational) (point : Point Rational)
    (originalPoint : (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = point)
    (admitted : selected.Admitted point) (nonzero : firstJet.tangent time ≠ 0)
    (speedUpper angularUpper read : Rational) :
    let data := Field.Differential.ofPoint partials point admitted
    let velocity : Point Rational := ⟨(firstJet.tangent time).re, (firstJet.tangent time).im⟩
    let derivative : Point Rational := ⟨(secondJet.tangent time).re, (secondJet.tangent time).im⟩
    let speed := velocity.x * (selected.determinant.derivative 0).eval (environment point) +
      velocity.y * (selected.determinant.derivative 1).eval (environment point)
    let row := data.form.matrix
    let variation := data.firstVariation velocity
    let density := calibratedDensity selected grid (grid.read 1)
    let scale := density.eval (environment point)
    let scaleTangent := velocity.x * (density.derivative 0).eval (environment point) +
      velocity.y * (density.derivative 1).eval (environment point)
    let reframed : Pair Rational 1 := ⟨row.a * velocity.x + row.b * velocity.y, scale * velocity.y⟩
    let tangent : Pair Rational 1 :=
      ⟨variation.a * velocity.x + variation.b * velocity.y + (row.a * derivative.x + row.b * derivative.y),
        scale * derivative.y + scaleTangent * velocity.y⟩
    let native := weightedAngularCoefficient firstJet secondJet connection (fun _ => 1) time
    let normalized := weightedAngularCoefficient firstJet secondJet connection
      (fun value => grid.density value / grid.read 1) time
    read = Differential.eta reframed tangent →
    domain.Contains (selected.formAt point).determinant →
    Fraction.abs speed ≤ speedUpper → Fraction.abs native ≤ angularUpper →
    Fraction.abs (read - normalized) ≤ (1 / 2 : Rational) ^ grid.depth *
      sideComparisonBudget domain speedUpper angularUpper := by
  let data := Field.Differential.ofPoint partials point admitted
  let d := data.form.determinant
  let density := calibratedDensity selected grid (grid.read 1)
  let scale := density.eval (environment point)
  let velocity : Point Rational := ⟨(firstJet.tangent time).re, (firstJet.tangent time).im⟩
  let scaleTangent := velocity.x * (density.derivative 0).eval (environment point) +
    velocity.y * (density.derivative 1).eval (environment point)
  let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let native := weightedAngularCoefficient firstJet secondJet connection (fun _ => 1) time
  let step := (1 / 2 : Rational) ^ grid.depth
  let law := (domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * domain.upper)
  let square := Quadrature.squareScale domain domain.lower
  let derivativeCost := step * (speedUpper * law)
  let squareCost := step * (domain.upper * square)
  dsimp only
  intro exactRead covered speedBound angleBound
  rw [data.determinant_derivative 0, data.determinant_derivative 1] at speedBound
  have inside : domain.Contains d := by
    change domain.Contains data.form.determinant
    rw [data.form_eq]
    exact covered
  have reading := calibratedDensity_readings connection grid (grid.read 1) point admitted 0
  have scaleOriginal : scale = grid.density d / grid.read 1 := by
    change density.eval (environment point) = _
    rw [reading.2.1, ← data.form_eq, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have calibrated := calibratedScale_bounds grid domain domainPositive containsOne inside
  have scaleFloor : calibratedScaleFloor domain ≤ scale := scaleOriginal.symm ▸ calibrated.2.1
  have scalePositive := calibrated.1.trans_le scaleFloor
  have derivativeRead := calibratedDensity_along_error_le connection grid (grid.read 1) point velocity admitted
    domainPositive containsOne.1 covered.1
  rw [data.determinant_derivative 0, data.determinant_derivative 1, ← data.form_eq] at derivativeRead
  have derivativeActual : Fraction.abs (scaleTangent - scale * (speed / (2 * d))) ≤
      Fraction.abs ((grid.read 1)⁻¹ * speed / 2) * (step * ((domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * d))) :=
    derivativeRead
  have defects := scaleDefects_le grid domain domainPositive containsOne inside scale speed scaleTangent speedUpper
    scaleOriginal speedBound derivativeActual
  have error := angularCoefficient_relativeError_le firstJet secondJet connection
    (fun value => grid.density value / grid.read 1) time point originalPoint admitted nonzero
    scale scaleTangent scalePositive derivativeCost squareCost scaleOriginal.symm defects.1 defects.2
  rw [exactRead]
  refine error.trans ?_
  rw [sideComparisonBudget_eq]
  exact relative_error_budget scale (calibratedScaleFloor domain) native angularUpper step law
    (domain.upper * square) speedUpper calibrated.1 scaleFloor angleBound
    ((Arithmetic.abs_nonneg_direct _).trans defects.1) ((Arithmetic.abs_nonneg_direct _).trans defects.2)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodFrame
