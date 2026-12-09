module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
import Purelib.Geometry.Plane.Metric.Field.Denominator
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Corner
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Expression
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Retained uncut angular frame of a quarter-period quadrature -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat
open Purelib.Integration.Partition renaming Interval → ClockInterval
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Prepared (UncutFrame MetricBounds UncutAngular CheckedFrameReading)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field}

set_option genInjectivity false in
/-- A frame using the same retained finite quarter-period scale on the original metric.

The symbolic density is used by the frame scanner. The original samples
and rational scale law are available for direct pointwise observations.
The cached uncut frame and its bounds keep the chosen strip and metric.
-/
public structure PeriodFrame (checked : Prepared strip cuts depth) (metric : Field)
    (grid : QuarterPeriod.Quadrature) (quarter : Rational) where
  /-- The actual retained rational density expression. -/
  density : RationalFunction 2
  /-- The expression is the original computed density divided by the supplied Euclidean sample. -/
  density_eq : density = RationalFunction.mul (RationalFunction.constant quarter⁻¹)
    (grid.densityExpression metric.determinant)
  /-- The original uncut frame and direction banks at that density. -/
  frame : UncutFrame checked metric density
  /-- The uncut frame was prepared on the same original metric and density. -/
  frame_eq : frame = checked.uncutFrame metric density
  /-- The original metric and density floors pay triangular winding. -/
  bounds : MetricBounds strip metric density
  /-- The original density is defined throughout the strip. -/
  defined : ∀ point, strip.Contains point → density.Defined (environment point)

namespace PeriodFrame

variable {grid : QuarterPeriod.Quadrature} {quarter : Rational}

/-- Read the defined original period density at an admitted metric point. -/
private theorem densityReading (metric : Field) (grid : QuarterPeriod.Quadrature) (quarter : Rational)
    (point : Point Rational) (admitted : metric.Admitted point) :
    let density := RationalFunction.mul (RationalFunction.constant quarter⁻¹)
      (grid.densityExpression metric.determinant)
    density.Defined (environment point) ∧
      density.eval (environment point) = quarter⁻¹ * grid.density (metric.formAt point).determinant := by
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  have determinantDefined := connection.determinant_defined point admitted.1
  have determinantValue := connection.determinant_eval point admitted.1
  rw [connection.determinant_eq] at determinantDefined determinantValue
  have determinantPositive : 0 < metric.determinant.eval (environment point) := determinantValue.symm ▸ admitted.2.2
  have model := grid.densityExpression_readings metric.determinant (environment point)
    determinantDefined determinantPositive 0
  refine ⟨RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) model.1, ?_⟩
  rw [RationalFunction.eval_mul, RationalFunction.eval_constant, model.2.1, determinantValue]

/-- Prepare the exact finite quadrature frame with original metric and positive-period bounds.

The determinant and mixed-entry ceilings concern the same original strip
as the metric admission. The density uses the supplied positive Euclidean
quarter observation. Its lower bound is selected before constructing rays.
-/
@[noinline] public def prepare (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (grid : QuarterPeriod.Quadrature)
    (quarter determinantUpper mixedSquared : Rational) (quarterPositive : 0 < quarter)
    (upperNonnegative : 0 ≤ determinantUpper) (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point → (metric.formAt point).determinant ≤ determinantUpper ∧
      (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared) : PeriodFrame checked metric grid quarter := by
  let scale := quarter⁻¹
  let density := RationalFunction.mul (RationalFunction.constant scale) (grid.densityExpression metric.determinant)
  let lower := admission.determinantLower / (1 + determinantUpper)
  have upperPlusPositive : 0 < 1 + determinantUpper :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) upperNonnegative
  have lowerPositive : 0 < lower := Field.div_pos_direct admission.determinant.property.1 upperPlusPositive
  have scalePositive : 0 < scale := Field.inv_pos_direct quarterPositive
  have readings (point : _) (inside : strip.Contains point) :
      density.Defined (environment point) ∧
        density.eval (environment point) = scale * grid.density (metric.formAt point).determinant := by
    exact densityReading metric grid quarter point (admission.admitted point inside)
  let metricBounds : MetricBounds strip metric density :=
    ⟨admission.admitted, admission.firstLower, scale * lower, mixedSquared, admission.first.property.1,
      Arithmetic.mul_pos_direct scalePositive lowerPositive, mixedNonnegative, fun point inside => by
        refine ⟨admission.first.property.2 point inside, ?_, (bounds point inside).2⟩
        rw [(readings point inside).2]
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct
          (grid.density_lower admission.determinant.property.1 (admission.determinant.property.2 point inside)
            (bounds point inside).1) scalePositive.le⟩
  exact ⟨density, rfl, checked.uncutFrame metric density, rfl, metricBounds, fun point inside =>
    (readings point inside).1⟩

/-- Prepare the selected metric frame using the original metric admission and the shared Euclidean reading.

The enclosing box supplies coefficient magnitude bounds at strip points.
The quadrature supplies the determinant weights. The positive Euclidean
quarter normalizes the original weights in the frame.
-/
@[noinline] public def ofMetricAtQuarter (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (grid : QuarterPeriod.Quadrature)
    (quarter : Rational) (quarterPositive : 0 < quarter) (ambient : Purelib.Geometry.Rational.Box)
    (enclosed : ∀ point, strip.Contains point → ambient.Contains ⟨point.x, point.y⟩) :
    PeriodFrame checked metric grid quarter := by
  let determinant := Field.DenominatorFloor.magnitudeCeiling admission.determinantDenominator ambient enclosed
  let mixed := Field.DenominatorFloor.squareCeiling admission.xyDenominator ambient enclosed
  refine prepare checked metric admission grid quarter determinant.val mixed.val
    quarterPositive determinant.property.1.le mixed.property.1 (fun point inside => ⟨?_, ?_⟩)
  · let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
    have original := connection.determinant_eval point (admission.defined point inside)
    rw [connection.determinant_eq] at original
    have positive : 0 < metric.determinant.eval (environment point) :=
      original.symm ▸ (admission.admitted point inside).2.2
    have upper := determinant.property.2 point inside
    rw [Bounds.Abs.abs_of_nonnegative positive.le, original] at upper
    exact upper
  · exact mixed.property.2 point inside

/-- Construct the original finite frame using its grid's Euclidean quarter sample. -/
@[noinline] public def ofMetric (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (grid : QuarterPeriod.Quadrature)
    (ambient : Purelib.Geometry.Rational.Box)
    (enclosed : ∀ point, strip.Contains point → ambient.Contains ⟨point.x, point.y⟩) :
    PeriodFrame checked metric grid (grid.read 1) :=
  let quarter := grid.read 1
  have positive : 0 < quarter := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  ofMetricAtQuarter checked metric admission grid quarter positive ambient enclosed

/-- The retained period density reads the original determinant weight divided by the same Euclidean quarter. -/
public theorem density_eval (saved : PeriodFrame checked metric grid quarter)
    (point : Point Rational) (inside : strip.Contains point) :
    saved.density.eval (environment point) = grid.density (metric.formAt point).determinant / quarter := by
  rw [saved.density_eq, (densityReading metric grid quarter point (saved.bounds.admitted point inside)).2,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual original uncut corner vertex belongs to its prepared strip. -/
private theorem corner_inside (checked : Prepared strip cuts depth) (side : Boundary.Index) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    strip.Contains ((Boundary.image chart side).eval ⟨1, 0⟩) :=
  checked.uncut_contains _ (Boundary.Side.image_mem (checked.uncut.regularAt checked.uncutCell) 1
    (by decide +kernel) (le_refl _))

/-- A fixed positive lower bound for the calibrated density at any stage on the determinant interval. -/
public def calibratedScaleFloor (domain : Interval.Bounds) : Rational :=
  domain.lower / (1 + domain.upper) * (1 / 2)

/-- A fixed upper bound for the calibrated density at any stage on the determinant interval. -/
public def calibratedScaleCeiling (domain : Interval.Bounds) : Rational :=
  domain.upper * (domain.lower / 2)⁻¹

/-- The fixed calibrated lower bound is strictly positive on an admitted determinant interval. -/
private theorem calibratedScaleFloor_positive (domain : Interval.Bounds)
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1) : 0 < calibratedScaleFloor domain := by
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have upperPositive := onePositive.trans_le containsOne.2
  have rawPositive := Field.div_pos_direct domainPositive
    (Arithmetic.add_pos_of_pos_of_nonneg_direct onePositive upperPositive.le)
  exact Arithmetic.mul_pos_direct rawPositive (by decide +kernel)

/-- The original dyadic quarter sample supplies stage-independent lower and upper calibrated densities. -/
public theorem calibratedScale_bounds (grid : QuarterPeriod.Quadrature) (domain : Interval.Bounds)
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    {parameter : Rational} (inside : domain.Contains parameter) :
    0 < calibratedScaleFloor domain ∧ calibratedScaleFloor domain ≤ grid.density parameter / grid.read 1 ∧
      grid.density parameter / grid.read 1 ≤ calibratedScaleCeiling domain := by
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have halfPositive : (0 : Rational) < 1 / 2 := by decide +kernel
  have upperPositive := onePositive.trans_le containsOne.2
  let rawFloor := domain.lower / (1 + domain.upper)
  have rawPositive : 0 < rawFloor :=
    Field.div_pos_direct domainPositive (Arithmetic.add_pos_of_pos_of_nonneg_direct onePositive upperPositive.le)
  have readPositive := onePositive.trans_le grid.one_le_read_one
  have readUpper := (grid.density_bounds (parameter := 1) (lower := 1) (upper := 1)
    onePositive (le_refl _) (le_refl _) (le_refl _)).2
  change 1 * grid.read 1 ≤ 1 * ((1 : Rational) / 2)⁻¹ at readUpper
  rw [Fraction.Field.one_mul, Fraction.Field.one_mul,
    show (((1 : Rational) / 2)⁻¹) = 2 by decide +kernel] at readUpper
  have inverseLower : (1 / 2 : Rational) ≤ (grid.read 1)⁻¹ :=
    (show (1 / 2 : Rational) = (2 : Rational)⁻¹ by decide +kernel).trans_le
      (Field.inv_le_inv_of_pos_direct readPositive readUpper)
  have inverseUpper : (grid.read 1)⁻¹ ≤ 1 :=
    (Field.inv_le_inv_of_pos_direct onePositive grid.one_le_read_one).trans_eq (by decide +kernel)
  have densityLower := grid.density_lower domainPositive inside.1 inside.2
  have densityUpper := grid.density_bounds domainPositive containsOne.1 inside.1 inside.2
  refine ⟨calibratedScaleFloor_positive domain domainPositive containsOne, ?_, ?_⟩
  · rw [Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_le_mul_direct densityLower inverseLower halfPositive.le (rawPositive.le.trans densityLower)
  · rw [Fraction.Field.div_eq_mul_inv_direct]
    exact (Arithmetic.mul_le_mul_direct densityUpper.2 inverseUpper
      (Field.inv_pos_direct readPositive).le (densityUpper.1.trans densityUpper.2)).trans_eq
        (Fraction.Field.mul_one_direct _)

/-- Pay the same original corner comparison using a supplied bound on the actual image norm. -/
private theorem corner_turningCoefficient_error_le_of_floor
    (saved : PeriodFrame checked metric grid (grid.read 1))
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Boundary.Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (normLower : Rational) (normPositive : 0 < normLower)
    (normPaid : normLower ≤ ((saved.frame.frame.get (.inr side)).direction.position 1 time).norm) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    let vertex := (Boundary.image chart side).eval ⟨1, 0⟩
    let determinant := (metric.formAt vertex).determinant
    let original := Boundary.Frame.weightedCornerCoefficient metric (saved.frame.corners side)
      (fun value => grid.density value / grid.read 1) time
    let vertical := ((saved.frame.corners side).chartPoint time).y
    let allowance := (1 / 2 : Rational) ^ grid.depth * QuarterPeriod.Quadrature.squareScale domain domain.lower
    Fraction.abs (((saved.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re - original) ≤
      Fraction.abs (original * (vertical * vertical)) * (determinant * allowance) / normLower := by
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let vertex := (Boundary.image chart side).eval ⟨1, 0⟩
  let determinant := (metric.formAt vertex).determinant
  let regular := whole.regularAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  let expressions := RationalMap.Expressions.ofMap chart.forward
  have inside := corner_inside checked side
  have admitted := saved.bounds.admitted vertex inside
  have scalePositive := saved.bounds.densityPositive.trans_le (saved.bounds.bounds vertex inside).2.1
  have densityDefined := saved.defined vertex inside
  have scaleOriginal := saved.density_eval vertex inside
  have squarePaid := grid.calibrated_density_square_error admitted.2.2.le
    (grid.parameter_square_to_one_error domain domainPositive containsOne (covered vertex inside))
  rw [← scaleOriginal] at squarePaid
  have paid := saved.frame.frame.corner_turningCoefficient_error_le regular proper expressions side time lower upper
    admitted densityDefined scalePositive _ _ normPositive normPaid squarePaid
  dsimp only at paid
  have original := Boundary.Frame.weightedCornerCoefficient_congr metric (saved.frame.corners side)
    (first := fun _ => saved.density.eval (environment vertex)) (last := fun value => grid.density value / grid.read 1)
    scaleOriginal time
  rw [original] at paid
  exact paid

/-- The selected quarter grid pays the actual framed corner's discrepancy from its original weighted coefficient.

The fixed vertex determinant lies in the covered parameter interval. The
same stage pays the entire corner, and its two original framed endpoint
rays supply one positive norm floor for every corner tag.
-/
public theorem corner_turningCoefficient_error_le
    (saved : PeriodFrame checked metric grid (grid.read 1))
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Boundary.Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    let vertex := (Boundary.image chart side).eval ⟨1, 0⟩
    let determinant := (metric.formAt vertex).determinant
    let original := Boundary.Frame.weightedCornerCoefficient metric (saved.frame.corners side)
      (fun value => grid.density value / grid.read 1) time
    let vertical := ((saved.frame.corners side).chartPoint time).y
    let normLower := Boundary.Frame.cornerNormFloor metric saved.density (Boundary.ofSlab checked.uncut
      checked.uncutCell) side
    let allowance := (1 / 2 : Rational) ^ grid.depth * QuarterPeriod.Quadrature.squareScale domain domain.lower
    Fraction.abs (((saved.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re - original) ≤
      Fraction.abs (original * (vertical * vertical)) * (determinant * allowance) / normLower := by
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let vertex := (Boundary.image chart side).eval ⟨1, 0⟩
  let regular := whole.regularAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  let expressions := RationalMap.Expressions.ofMap chart.forward
  have inside := corner_inside checked side
  have admitted := saved.bounds.admitted vertex inside
  have scalePositive := saved.bounds.densityPositive.trans_le (saved.bounds.bounds vertex inside).2.1
  have normPositive := Boundary.Frame.cornerNormFloor_positive metric saved.density
    (Boundary.ofSlab whole only) regular proper expressions side admitted scalePositive
  have normPaid := saved.frame.frame.cornerNormFloor_le regular proper expressions side time lower upper
    admitted (saved.defined vertex inside)
  exact saved.corner_turningCoefficient_error_le_of_floor domain domainPositive containsOne covered side time lower
    upper _ normPositive normPaid

/-- A stage-independent scalar for the geometric decay of one original corner's comparison.

The determinant interval supplies uniform density bounds, and the same
original vertex rays bound the numerator and the framed norm. Refining the
period grid changes only the geometric decay factor.
-/
public def cornerComparisonScale (checked : Prepared strip cuts depth) (metric : Field)
    (domain : Interval.Bounds) (side : Boundary.Index) : Rational :=
  let geometry := Boundary.ofSlab checked.uncut checked.uncutCell
  let numerator := Boundary.Frame.cornerNumeratorMagnitude metric geometry side (fun _ => calibratedScaleCeiling domain)
  let normLower := Boundary.Frame.cornerNormFloorAtScale metric (calibratedScaleFloor domain) geometry side
  numerator * QuarterPeriod.Quadrature.squareScale domain domain.lower / normLower

/-- Metric admission and a positive covered determinant interval make the stage-independent scalar nonnegative. -/
public theorem cornerComparisonScale_nonnegative (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (domain : Interval.Bounds)
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (side : Boundary.Index) : 0 ≤ cornerComparisonScale checked metric domain side := by
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let geometry := Boundary.ofSlab whole only
  let vertex := (Boundary.image chart side).eval ⟨1, 0⟩
  let regular := whole.regularAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  let expressions := RationalMap.Expressions.ofMap chart.forward
  have admitted := admission.admitted vertex (corner_inside checked side)
  have positive := Boundary.Frame.cornerNormFloorAtScale_positive metric (calibratedScaleFloor domain) geometry
    regular proper expressions side admitted (calibratedScaleFloor_positive domain domainPositive containsOne)
  have numerator := Boundary.Frame.cornerNumeratorMagnitude_nonnegative metric geometry side
    (fun _ => calibratedScaleCeiling domain)
  have allowance := QuarterPeriod.Quadrature.squareScale_nonnegative domain domainPositive (le_refl _)
  exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct numerator allowance) positive.le

/-- The same depth-dependent rational budget pays every tag of this original corner. -/
public def cornerComparisonBudget (_saved : PeriodFrame checked metric grid (grid.read 1))
    (domain : Interval.Bounds) (side : Boundary.Index) : Rational :=
  (1 / 2 : Rational) ^ grid.depth * cornerComparisonScale checked metric domain side

/-- The finite corner budget is the original corner rate times the retained period width. -/
public theorem cornerComparisonBudget_eq (saved : PeriodFrame checked metric grid (grid.read 1))
    (domain : Interval.Bounds) (side : Boundary.Index) :
    saved.cornerComparisonBudget domain side = (1 / 2 : Rational) ^ grid.depth *
      cornerComparisonScale checked metric domain side := (rfl)

/-- The single computed corner budget pays the actual coefficient discrepancy at every original tag. -/
public theorem corner_turningCoefficient_uniform_error_le
    (saved : PeriodFrame checked metric grid (grid.read 1))
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Boundary.Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let original := Boundary.Frame.weightedCornerCoefficient metric (saved.frame.corners side)
      (fun value => grid.density value / grid.read 1) time
    Fraction.abs (((saved.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re - original) ≤
      saved.cornerComparisonBudget domain side := by
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let geometry := Boundary.ofSlab whole only
  let vertex := (Boundary.image chart side).eval ⟨1, 0⟩
  let determinant := (metric.formAt vertex).determinant
  let regular := whole.regularAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  let expressions := RationalMap.Expressions.ofMap chart.forward
  let weight (value : Rational) := grid.density value / grid.read 1
  let normLower := Boundary.Frame.cornerNormFloorAtScale metric (calibratedScaleFloor domain) geometry side
  let allowance := (1 / 2 : Rational) ^ grid.depth * QuarterPeriod.Quadrature.squareScale domain domain.lower
  let original := Boundary.Frame.weightedCornerCoefficient metric (saved.frame.corners side) weight time
  let vertical := ((saved.frame.corners side).chartPoint time).y
  let numerator := Boundary.Frame.cornerNumeratorMagnitude metric geometry side (fun _ => calibratedScaleCeiling domain)
  have inside := corner_inside checked side
  have admitted := saved.bounds.admitted vertex inside
  have scaleOriginal := saved.density_eval vertex inside
  have scales := calibratedScale_bounds grid domain domainPositive containsOne (covered vertex inside)
  have normPositive := Boundary.Frame.cornerNormFloorAtScale_positive metric (calibratedScaleFloor domain) geometry
    regular proper expressions side admitted scales.1
  have normPaid := saved.frame.frame.cornerNormFloorAtScale_le regular proper expressions side time lower upper
    admitted (saved.defined vertex inside) _ scales.1.le (scales.2.1.trans_eq scaleOriginal.symm)
  have weighted := Boundary.Frame.weightedCornerCoefficient_vertical_le metric (saved.frame.corners side) weight
    regular proper expressions time admitted
  have magnitude := Boundary.Frame.cornerNumeratorMagnitude_le metric geometry side weight
    (calibratedScaleCeiling domain) (scales.1.le.trans scales.2.1) scales.2.2
  change Fraction.abs (original * (vertical * vertical)) * determinant ≤ _ at weighted
  have allowanceNonnegative : 0 ≤ allowance := Arithmetic.mul_nonneg_direct
    (Arithmetic.pow_nonneg_direct (by decide +kernel) grid.depth)
    (QuarterPeriod.Quadrature.squareScale_nonnegative domain domainPositive (le_refl _))
  have paid := saved.corner_turningCoefficient_error_le_of_floor domain domainPositive containsOne covered side time
    lower upper normLower normPositive normPaid
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct (weighted.trans magnitude) allowanceNonnegative
  have divide := Arithmetic.mul_le_mul_of_nonneg_right_direct scaled (Field.inv_pos_direct normPositive).le
  have left : Fraction.abs (original * (vertical * vertical)) * (determinant * allowance) / normLower =
      (((Fraction.abs (original * (vertical * vertical)) * determinant) * allowance) * normLower⁻¹) := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have right : numerator * allowance * normLower⁻¹ = saved.cornerComparisonBudget domain side := by
    change numerator * allowance * normLower⁻¹ = (1 / 2 : Rational) ^ grid.depth *
      (numerator * QuarterPeriod.Quadrature.squareScale domain domain.lower / normLower)
    rw [Fraction.Field.div_eq_mul_inv_direct (numerator * QuarterPeriod.Quadrature.squareScale domain domain.lower)
      normLower]
    dsimp only [allowance]
    ring1
  exact paid.trans (left.trans_le (divide.trans_eq right))

/-- Compare the two signed readings on the same original ordered corner tags.

The selected sample word is used on both sides. Their exact total length
is one, so the same uniform pointwise budget pays their difference.
-/
public theorem corner_tagged_error_le (saved : PeriodFrame checked metric grid (grid.read 1))
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Boundary.Index) {cells : List ClockInterval} (chain : ClockInterval.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) :
    let original := Boundary.Frame.weightedCornerCoefficient metric (saved.frame.corners side)
      (fun value => grid.density value / grid.read 1)
    let framed := fun time => ((saved.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re
    Fraction.abs (ClockInterval.taggedReading cells framed - ClockInterval.taggedReading cells original) ≤
      saved.cornerComparisonBudget domain side := by
  let original := Boundary.Frame.weightedCornerCoefficient metric (saved.frame.corners side)
    (fun value => grid.density value / grid.read 1)
  let framed := fun time => ((saved.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re
  have paid := chain.weightedReading_sub_le (fun cell member => (contained cell member).2.1)
    (fun cell => framed cell.start) (fun cell => original cell.start) (fun cell member =>
      let bounds := contained cell member
      saved.corner_turningCoefficient_uniform_error_le domain domainPositive containsOne covered side cell.start
        bounds.1 (bounds.2.1.trans bounds.2.2))
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- The calibrated corner comparison retains the original raw signed corner reading.

The same fixed Euclidean quarter divides the already tagged original
corner reading. The same frame tags and scalar budget pay the comparison.
-/
public theorem corner_tagged_raw_error_le (saved : PeriodFrame checked metric grid (grid.read 1))
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Boundary.Index) {cells : List ClockInterval} (chain : ClockInterval.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) :
    let original := Boundary.Frame.weightedCornerCoefficient metric (saved.frame.corners side) grid.density
    let framed := fun time => ((saved.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re
    Fraction.abs (ClockInterval.taggedReading cells framed -
      ClockInterval.taggedReading cells original / grid.read 1) ≤ saved.cornerComparisonBudget domain side := by
  let corner := saved.frame.corners side
  let original := Boundary.Frame.weightedCornerCoefficient metric corner grid.density
  have divided : ClockInterval.taggedReading cells
      (Boundary.Frame.weightedCornerCoefficient metric corner (fun value => grid.density value / grid.read 1)) =
      ClockInterval.taggedReading cells original / grid.read 1 :=
    (ClockInterval.taggedReading_congr cells (fun cell _ =>
      Boundary.Frame.weightedCornerCoefficient_div metric corner grid.density (grid.read 1) cell.start)).trans
      (ClockInterval.taggedReading_div cells original (grid.read 1))
  have paid := saved.corner_tagged_error_le domain domainPositive containsOne covered side chain contained
  dsimp only at paid
  rw [divided] at paid
  exact paid

/-- Scan the actual retained period frame and calibrate its closed word in Euclidean turn units.

Bounded failures retain the original unresolved native or framed
occurrences. Successful output uses the same frame, exact checked scans
and Euclidean canonical period.
-/
@[noinline] public def readWithAngular (saved : PeriodFrame checked metric grid quarter) (rayDepth : Nat)
    {Result : UncutAngular saved.frame 1 → Type u}
    (read : (angular : UncutAngular saved.frame 1) → Result angular) :
    CheckedFrameReading saved.frame 1 rayDepth Result :=
  saved.frame.readWithAngular (by decide +kernel) saved.defined saved.bounds rayDepth read

end PeriodFrame

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
