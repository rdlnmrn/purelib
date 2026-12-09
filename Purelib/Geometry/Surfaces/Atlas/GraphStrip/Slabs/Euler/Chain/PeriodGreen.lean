module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReading
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Period.Boundary
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Bounds
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Green payment for the retained rational-period Euler samples -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}

set_option genInjectivity false in
/-- The bounds for the Green defect in the actual original chart.

The determinant interval and weighted defect are independent of the
auxiliary quadrature. They depend on the original strip and metric only.
-/
public structure PeriodGreenBounds (checked : Prepared strip cuts depth) {metric : Field}
    {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
    (curvature : Curvature.Expressions connection) (chart : RationalMap.Expressions strip.forward)
    (admission : MetricAdmission strip metric) where
  /-- The determinant lower bound, also a valid floor for the Euclidean kernel. -/
  lower : Rational
  /-- The determinant upper bound on the strip. -/
  upper : Rational
  /-- The absolute spatial coefficient of the exterior defect including its chart Jacobian. -/
  magnitude : Rational
  /-- The retained determinant lower bound is positive. -/
  positive : 0 < lower
  /-- The floor also bounds the Euclidean period parameter. -/
  unit : lower ≤ 1
  /-- The determinant upper bound is nonnegative. -/
  upperNonnegative : 0 ≤ upper
  /-- An upper bound on the weighted absolute defect is nonnegative. -/
  magnitudeNonnegative : 0 ≤ magnitude
  /-- Each physical point uses the same original determinant bounds. -/
  determinantBounds : ∀ point : Point Rational, strip.Contains point →
    lower ≤ (metric.formAt point).determinant ∧ (metric.formAt point).determinant ≤ upper
  /-- Each chart tag uses its original physical coefficient and original Jacobian. -/
  defectBound : ∀ (tag : Canonical) (inside : strip.box.Contains tag),
    Fraction.abs (Curvature.Expressions.Density.periodExteriorDefectScale
      (Curvature.Values.ofExpressions connection (strip.forward.eval ⟨tag.re, tag.im⟩) (admission.admitted _
        ((GraphStrip.chart checked.regular).image_mem ⟨tag.re, tag.im⟩ inside))).differential) *
      Fraction.abs (chart.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤ magnitude

namespace PeriodGreenBounds

/-- Bound the selected original metric, connection, and chart without choosing a period depth. -/
@[noinline] public def ofMetric (checked : Prepared strip cuts depth) {metric : Field}
    {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
    (curvature : Curvature.Expressions connection) (chart : RationalMap.Expressions strip.forward)
    (admission : MetricAdmission strip metric) (ambient : Box)
    (enclosed : ∀ point, strip.Contains point → ambient.Contains ⟨point.x, point.y⟩) :
    PeriodGreenBounds checked curvature chart admission := by
  let lower := min admission.determinantLower 1
  let determinant := admission.determinantDenominator.magnitudeCeiling ambient enclosed
  let jacobian := checked.periodJacobianBounds chart
  let defect := Curvature.Expressions.Density.Period.defectCeiling curvature admission ambient enclosed
  have lowerPositive : 0 < lower := Basic.lt_min admission.determinant.property.1 (by decide +kernel)
  refine ⟨lower, determinant.val, defect.val * jacobian.val.value, lowerPositive, Basic.min_le_right _ _,
    determinant.property.1.le, Arithmetic.mul_nonneg_direct defect.property.1 jacobian.property.1, ?_, ?_⟩
  · intro point inside
    have admitted := admission.admitted point inside
    constructor
    · exact (Basic.min_le_left _ _).trans (admission.determinant.property.2 point inside)
    · have value_eq : metric.determinant.eval (environment point) = (metric.formAt point).determinant :=
        (congrArg (fun expression => expression.eval (environment point)) connection.determinant_eq).symm.trans
          (connection.determinant_eval point admitted.1)
      calc
        _ = Fraction.abs ((metric.formAt point).determinant) := (abs_of_nonnegative admitted.2.2.le).symm
        _ = Fraction.abs (metric.determinant.eval (environment point)) := congrArg Fraction.abs value_eq.symm
        _ ≤ _ := determinant.property.2 point inside
  · intro tag inside
    let point := strip.forward.eval ⟨tag.re, tag.im⟩
    have image := (GraphStrip.chart checked.regular).image_mem ⟨tag.re, tag.im⟩ inside
    have defectPaid := defect.property.2 point image
    have jacobianPaid := jacobian.magnitude tag inside
    exact Arithmetic.mul_le_mul_direct defectPaid jacobianPaid (Arithmetic.abs_nonneg_direct _) defect.property.1

variable {checked : Prepared strip cuts depth} {metric : Field}
variable {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
variable {curvature : Curvature.Expressions connection} {chart : RationalMap.Expressions strip.forward}
variable {admission : MetricAdmission strip metric}

/-- The absolute error coefficient multiplying the period grid width in the Green estimate. -/
@[expose] public def scale (bounds : PeriodGreenBounds checked curvature chart admission) : Rational :=
  Box.Content.boxContent strip.box * ((bounds.lower / 2)⁻¹ ^ 2 * (5 + 3 * bounds.upper)) * bounds.magnitude

/-- The period error coefficient is nonnegative. -/
public theorem scale_nonnegative (bounds : PeriodGreenBounds checked curvature chart admission) : 0 ≤ bounds.scale := by
  have sum : 0 ≤ 5 + 3 * bounds.upper := by
    change (0 : Rational) + 0 ≤ _
    exact Arithmetic.add_le_add_direct (by decide +kernel)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) bounds.upperNonnegative)
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (Box.Content.boxContent_nonneg _)
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) sum)) bounds.magnitudeNonnegative

/-- Select an auxiliary depth that pays half of a positive Green tolerance. -/
@[expose] public def requestDepth (bounds : PeriodGreenBounds checked curvature chart admission)
    (tolerance : Rational) : Nat :=
  firstQuarterBelow (bounds.scale ^ 2) 0 ((tolerance / 2) ^ 2)

/-- Every later auxiliary grid pays the same period portion of the Green error budget. -/
public theorem requestDepth_paid (bounds : PeriodGreenBounds checked curvature chart admission)
    {tolerance : Rational} (positive : 0 < tolerance) {stage : Nat}
    (later : bounds.requestDepth tolerance ≤ stage) :
    (1 / 2 : Rational) ^ stage * bounds.scale ≤ tolerance / 2 := by
  have halfPositive : 0 < tolerance / 2 := Field.div_pos_direct positive (by decide +kernel)
  have squareNonnegative := Arithmetic.sq_nonneg_direct bounds.scale
  have close := (quarterRadius_antitone squareNonnegative later).trans
    (firstQuarterBelow_accurate _ squareNonnegative 0 _ (Arithmetic.exact_rational_sq_pos halfPositive.ne')).le
  refine Arithmetic.le_of_sq_le_sq_direct halfPositive.le ?_
  rw [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, Fraction.Field.mul_comm,
    ← quarterRadius_eq_mul_pow]
  exact close

end PeriodGreenBounds

/-- Read the same original tags after identifying the uncut and original chart boxes. -/
private theorem reading_cast {first last : Box} (same : first = last) (mesh : Mesh last)
    (source : Canonical → Rational) : (same.symm ▸ mesh : Mesh first).reading source = mesh.reading source := by
  cases same
  rfl

/-- Reserve the remaining Green allowance for the actual area and side requests. -/
@[expose] public def Prepared.periodGreenRadius (_checked : Prepared strip cuts depth)
    (tolerance : Rational) : Rational :=
  (tolerance / 2) / (Box.Content.boxContent strip.box + 2)

/-- The original box content gives a positive area and side tolerance. -/
public theorem Prepared.periodGreenRadius_pos (checked : Prepared strip cuts depth)
    {tolerance : Rational} (positive : 0 < tolerance) : 0 < checked.periodGreenRadius tolerance :=
  Field.div_pos_direct (Field.div_pos_direct positive (by decide +kernel))
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Box.Content.boxContent_nonneg _) (by decide +kernel))

namespace PeriodEulerSamples

variable {checked : Prepared strip cuts depth} {metric : Field} {grid : QuarterPeriod.Quadrature}
variable {saved : PeriodEulerSources checked metric grid}

/-- The original curvature and connection observations satisfy the signed Green error bound.

The error accounts for the auxiliary period, actual spatial mesh, and
actual directed boundary tags. It is stated in the original raw period units.
-/
public theorem green_error_le (samples : PeriodEulerSamples saved) (admission : MetricAdmission strip metric)
    (bounds : PeriodGreenBounds checked saved.curvature saved.chart admission)
    (clock : QuarterPeriod.Quadrature) (clock_eq : samples.clock = clock.cells)
    (radius : Rational) (positive : 0 < radius)
    (fine : samples.mesh.Fine (saved.green.meshTolerance radius)) (stage : Nat)
    (stagePaid : saved.green.boundaryStage radius ≤ stage) (clockPaid : saved.green.clockDepth radius ≤ clock.depth) :
    Fraction.abs (samples.curvature.total + samples.connection) ≤
      (1 / 2 : Rational) ^ grid.depth * bounds.scale + radius * (Box.Content.boxContent strip.box + 2) := by
  let whole := checked.uncut
  let only := checked.uncutCell
  have boxEq : (whole.slabs.stripAt only).box = strip.box := congrArg GraphStrip.box checked.uncut_strip
  let mesh : Mesh (whole.slabs.stripAt only).box := boxEq.symm ▸ samples.mesh
  have geomFine {first last : Box} (same : first = last) (original : Mesh last) (distance : Rational)
      (paid : original.Fine distance) : (same.symm ▸ original : Mesh first).Fine distance := by
    cases same
    exact paid
  have mem (tag : Canonical) (inside : (whole.slabs.stripAt only).box.Contains tag) :
      strip.Contains (strip.forward.eval ⟨tag.re, tag.im⟩) :=
    (GraphStrip.chart checked.regular).image_mem ⟨tag.re, tag.im⟩ (boxEq ▸ inside)
  have determinant (tag : Canonical) (inside : (whole.slabs.stripAt only).box.Contains tag) :
      let point := strip.forward.eval ⟨tag.re, tag.im⟩
      bounds.lower ≤ saved.connection.determinant.eval (environment point) ∧
        saved.connection.determinant.eval (environment point) ≤ bounds.upper := by
    let point := strip.forward.eval ⟨tag.re, tag.im⟩
    have image := mem tag inside
    dsimp only
    rw [saved.connection.determinant_eval point (admission.defined point image)]
    exact bounds.determinantBounds point image
  have area := saved.green.signed_area_sub_side_le checked.regular admission radius positive mesh
    (geomFine boxEq samples.mesh _ fine) stage
    ((saved.green.sampleStage_le_boundaryStage radius).trans stagePaid) bounds.positive bounds.unit mem
    determinant
    (fun tag inside => bounds.defectBound tag (boxEq ▸ inside))
  have areaRead : mesh.reading (fun tag =>
      Curvature.Expressions.Density.Period.areaAt saved.curvature grid (strip.forward.eval ⟨tag.re, tag.im⟩) *
        saved.chart.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) =
      -samples.curvature.total := by
    rw [Curvature.Expressions.Density.Period.areaReading_eq_neg saved.chart saved.curvature grid mesh,
      samples.curvature.total_reading]
    exact congrArg Neg.neg (reading_cast boxEq _ saved.nativeCurvature)
  dsimp only at area
  rw [areaRead] at area
  rw [show Box.Content.boxContent (whole.slabs.stripAt only).box = Box.Content.boxContent strip.box from
    congrArg Box.Content.boxContent boxEq] at area
  have sides := saved.green.sideSample_sub_taggedSides_le radius positive clock stage stagePaid clockPaid
  have sameSides : saved.green.taggedSides clock = samples.connection := by
    rw [samples.connection_eq, clock_eq, saved.green.taggedSides_eq_physical checked.regular admission clock
      (Boundary.ofSlab whole only)]
    apply congrArg List.sum
    apply Purelib.Data.List.OfFn.Basic.ofFn_congr
    intro side
    exact (saved.connectionReading_eq side clock.cells).symm
  rw [sameSides] at sides
  let exterior := saved.green.sideSample stage
  rw [show samples.curvature.total + samples.connection =
    -(-samples.curvature.total - exterior + (exterior - samples.connection)) by ring1, abs_neg_direct]
  have paid := (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct area sides)
  exact paid.trans_eq (by unfold PeriodGreenBounds.scale; ring1)

/-- The selected period, area, and boundary stages jointly pay the original raw Green target. -/
public theorem green_paid (samples : PeriodEulerSamples saved) (admission : MetricAdmission strip metric)
    (bounds : PeriodGreenBounds checked saved.curvature saved.chart admission)
    (clock : QuarterPeriod.Quadrature) (clock_eq : samples.clock = clock.cells)
    (tolerance : Rational) (positive : 0 < tolerance)
    (fine : samples.mesh.Fine (saved.green.meshTolerance (checked.periodGreenRadius tolerance))) (stage : Nat)
    (stagePaid : saved.green.boundaryStage (checked.periodGreenRadius tolerance) ≤ stage)
    (clockPaid : saved.green.clockDepth (checked.periodGreenRadius tolerance) ≤ clock.depth)
    (periodPaid : bounds.requestDepth tolerance ≤ grid.depth) :
    Fraction.abs (samples.curvature.total + samples.connection) ≤ tolerance := by
  let radius := checked.periodGreenRadius tolerance
  have error := samples.green_error_le admission bounds clock clock_eq radius
    (checked.periodGreenRadius_pos positive) fine stage stagePaid clockPaid
  have positiveContent : 0 < Box.Content.boxContent strip.box + 2 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Box.Content.boxContent_nonneg _) (by decide +kernel)
  have spatial : radius * (Box.Content.boxContent strip.box + 2) = tolerance / 2 :=
    Fraction.Field.div_mul_cancel_of_ne _ _ positiveContent.ne'
  rw [spatial] at error
  exact error.trans ((Arithmetic.add_le_add_right_direct (bounds.requestDepth_paid positive periodPaid) _).trans_eq
    (calc
      tolerance / 2 + tolerance / 2 = tolerance * ((2 : Rational)⁻¹ + 2⁻¹) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = tolerance := by
        rw [show (2 : Rational)⁻¹ + 2⁻¹ = 1 by decide +kernel, Fraction.Field.mul_one_direct]))

end PeriodEulerSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
