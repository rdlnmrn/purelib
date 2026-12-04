module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReading
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Request
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation.Source
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Denominator
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Independently tagged physical observations of the selected original metric -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → SideCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field} {grid : QuarterPeriod.Quadrature}
variable {saved : PeriodEulerSources checked metric grid} {ambient : Box} {nativeTolerance rawTarget : Rational}

namespace PeriodEulerSources

/-- Select independent Gaussian curvature tags for the original metric at or after the supplied depth.

The selected native mesh pays the caller's squared fineness request.
The relation to the independently masked physical observation pays the
raw squared target in the same period units. The metric needs a
denominator floor only on the actual strip.
-/
@[noinline] public def selectPhysicalFrom (saved : PeriodEulerSources checked metric grid)
    (admission : MetricAdmission strip metric) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    (minimum : Nat) (nativeTolerance rawTarget : Rational)
    (nativePositive : 0 < nativeTolerance) (rawPositive : 0 < rawTarget) :
    {selection : TaggedSelection strip saved.chart ambient saved.physicalCurvature nativeTolerance rawTarget //
      minimum ≤ selection.depth} := by
  let region (tag : Canonical) := strip.Contains ⟨tag.re, tag.im⟩
  let determinant := admission.determinantDenominator
  let coefficient := admission.gaussianDenominator saved.curvature
  let determinantBounds := Box.AbsoluteBoundsOn.ofQuotient metric.determinant ambient region
    (contains_in_rect across enclosed) determinant.val determinant.property.1
    (fun tag inside => determinant.property.2 ⟨tag.re, tag.im⟩ inside)
  let coefficientBounds := Box.AbsoluteBoundsOn.ofQuotient saved.curvature.gaussian ambient region
    (contains_in_rect across enclosed) coefficient.val coefficient.property.1
    (fun tag inside => coefficient.property.2 ⟨tag.re, tag.im⟩ inside)
  have lower (tag : Canonical) (inside : region tag) : admission.determinantLower ≤ determinantAt metric tag := by
    let point : Purelib.Geometry.Plane.Point Rational := ⟨tag.re, tag.im⟩
    change admission.determinantLower ≤ metric.determinant.eval (environment point)
    have eval := saved.connection.determinant_eval point (admission.defined point inside)
    rw [saved.connection.determinant_eq] at eval
    exact (admission.determinant.property.2 point inside).trans_eq eval.symm
  let bounds := periodDensityBoundsOn grid determinantBounds coefficientBounds admission.determinantLower
    admission.determinant.property.1 lower
  exact selectUniformComparisonOnStripFrom checked.regular saved.chart ambient across enclosed bounds.val.slope
    bounds.val.value bounds.property.2.1 bounds.property.1 bounds.magnitude bounds.vertical
    minimum nativeTolerance rawTarget nativePositive rawPositive

/-- Select independent native and physical curvature observations on the original strip. -/
@[noinline] public def selectPhysical (saved : PeriodEulerSources checked metric grid)
    (admission : MetricAdmission strip metric) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    (nativeTolerance rawTarget : Rational) (nativePositive : 0 < nativeTolerance) (rawPositive : 0 < rawTarget) :
    TaggedSelection strip saved.chart ambient saved.physicalCurvature nativeTolerance rawTarget :=
  (saved.selectPhysicalFrom admission ambient across enclosed 0 nativeTolerance rawTarget
    nativePositive rawPositive).val

end PeriodEulerSources

set_option genInjectivity false in
/-- Native signed Euler samples with the same independently observed physical curvature.

The native terms consume the exact curvature cache selected alongside the
physical observations. The chart and physical readings share the original
metric, period grid, and raw units.
-/
public structure PeriodEulerPhysicalSamples (saved : PeriodEulerSources checked metric grid)
    (ambient : Box) (nativeTolerance rawTarget : Rational) where
  /-- The selected pair of exact native and physical curvature observations. -/
  selected : TaggedSelection strip saved.chart ambient saved.physicalCurvature nativeTolerance rawTarget
  /-- The original native Green and winding terms. -/
  signed : PeriodEulerSamples saved
  /-- The original native mesh comes from the paired selection. -/
  mesh_eq : signed.mesh = Mesh.uniform strip.box selected.depth
  /-- The original native area is the exact cached paired area with its source transported. -/
  area_eq : signed.curvature.total = selected.native.total

namespace PeriodEulerPhysicalSamples

/-- Consume the selected original native cache and evaluate the directed side and vertex terms. -/
@[noinline] public def observe
    (selection : TaggedSelection strip saved.chart ambient saved.physicalCurvature nativeTolerance rawTarget)
    (clock : List SideCell) : PeriodEulerPhysicalSamples saved ambient nativeTolerance rawTarget :=
  let area := selection.native.congrSource saved.physicalCurvature_pullback
  ⟨selection, PeriodEulerSamples.observe saved area clock, PeriodEulerSamples.observe_mesh area clock,
    (PeriodEulerSamples.observe_area area clock).trans
      (selection.native.congrSource_total saved.physicalCurvature_pullback)⟩

/-- The adopted native observation keeps the exact mesh of its physical comparison. -/
public theorem observe_mesh
    (selection : TaggedSelection strip saved.chart ambient saved.physicalCurvature nativeTolerance rawTarget)
    (clock : List SideCell) : (observe selection clock).signed.mesh = Mesh.uniform strip.box selection.depth :=
  PeriodEulerSamples.observe_mesh (selection.native.congrSource saved.physicalCurvature_pullback) clock

/-- The original side and corner readings retain their supplied clock intervals. -/
public theorem observe_clock
    (selection : TaggedSelection strip saved.chart ambient saved.physicalCurvature nativeTolerance rawTarget)
    (clock : List SideCell) : (observe selection clock).signed.clock = clock :=
  PeriodEulerSamples.observe_clock (selection.native.congrSource saved.physicalCurvature_pullback) clock

/-- The signed curvature observation pays the fineness selected with its physical partner. -/
public theorem native_fine (samples : PeriodEulerPhysicalSamples saved ambient nativeTolerance rawTarget) :
    samples.signed.mesh.Fine nativeTolerance :=
  samples.mesh_eq.symm ▸ samples.selected.native_fine

/-- The exact independently masked curvature reading in the original full-turn units. -/
@[expose] public def curvatureTurns
    (samples : PeriodEulerPhysicalSamples saved ambient nativeTolerance rawTarget) : Rational :=
  (samples.selected.physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total /
    saved.fullTurnDenominator

/-- The actual native curvature and its independently masked partner pay the raw comparison request. -/
public theorem raw_paid (samples : PeriodEulerPhysicalSamples saved ambient nativeTolerance rawTarget) :
    (samples.signed.curvature.total -
      (samples.selected.physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total) ^ 2 < rawTarget :=
  samples.area_eq.symm ▸ samples.selected.raw_paid

/-- Dividing both observations by a full-turn denominator pays a normalized squared comparison. -/
private theorem normalized_error (native physical period target : Rational)
    (periodFloor : 4 ≤ period) (raw : (native - physical) ^ 2 < target) :
    (native / period - physical / period) ^ 2 < target / 16 := by
  have squaredFloor : 16 ≤ period ^ 2 := by
    have price := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 4) periodFloor 2
    exact (show (16 : Rational) = 4 ^ 2 by decide +kernel).trans_le price
  have squaredPositive : 0 < period ^ 2 :=
    (show (0 : Rational) < 16 by decide +kernel).trans_le squaredFloor
  have rawPositive := (Arithmetic.sq_nonneg_direct (native - physical)).trans_lt raw
  have difference : native / period - physical / period = (native - physical) / period := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have comparison : (native - physical) ^ 2 / period ^ 2 < target / period ^ 2 :=
    Arithmetic.mul_lt_mul_of_pos_right_direct raw (Field.inv_pos_direct squaredPositive)
  have squared_eq : ((native - physical) / period) ^ 2 = (native - physical) ^ 2 / period ^ 2 := by
    rw [pow_two, Fraction.Field.div_mul_div_direct]
    rw [pow_two (native - physical), pow_two period]
  exact (congrArg (fun value : Rational => value ^ 2) difference).trans_lt
    (squared_eq.trans_lt (comparison.trans_le
      (Field.div_le_div_of_nonneg_left_direct rawPositive.le (by decide +kernel) squaredFloor)))

/-- The two original normalized curvature readings pay the same comparison in full turns. -/
public theorem curvature_error (samples : PeriodEulerPhysicalSamples saved ambient nativeTolerance rawTarget) :
    (samples.signed.curvatureTurns - samples.curvatureTurns) ^ 2 < rawTarget / 16 :=
  normalized_error _ _ _ _ (saved.fullTurnDenominator_eq.symm ▸ grid.four_le_fullTurnDenominator)
    samples.raw_paid

end PeriodEulerPhysicalSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
