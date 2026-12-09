module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
public import Purelib.Geometry.Plane.Metric.Field.Denominator
import Purelib.Geometry.Plane.Metric.Field.Angular
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Geodesic
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side.Floor
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.SideBounds
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Jet
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original uncut side determinant and angular magnitude bounds -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (MetricAdmission)

variable {chart strip : GraphStrip} {side : Index} {metric : Field}

/-- Read the derivative of the selected determinant along the original spatial side. -/
@[expose] public def determinantSpeed (native : Side chart side) (metric : Field)
    (prepared : Prepared native.differential.tangentCurve 0 1)
    (time : Rational) : Rational :=
  let point := (Boundary.image chart side).eval ⟨time, 0⟩
  let velocity := prepared.chartPoint time
  velocity.x * (metric.determinant.derivative 0).eval (environment point) +
    velocity.y * (metric.determinant.derivative 1).eval (environment point)

set_option genInjectivity false in
/-- Uniform determinant speed and unweighted angular bounds for one original directed side.

The bounds apply to every clock of the same original directed side and
any original metric differential and connection caches. No quadrature or
frame approximant appears in the certificate inputs.
-/
public structure AngularBounds (native : Side chart side) (metric : Field) where
  /-- An upper bound on the absolute original metric determinant speed. -/
  speed : Rational
  /-- An upper bound on the absolute original unweighted angular coefficient. -/
  angular : Rational
  /-- Pay the two actual coefficient magnitudes at the original side clock. -/
  paid : ∀ {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (prepared : Prepared native.differential.tangentCurve 0 1) (time : Rational), 0 ≤ time → time ≤ 1 →
    Fraction.abs (native.determinantSpeed metric prepared time) ≤ speed ∧
      Fraction.abs (native.angularCoefficient prepared.differential connection (fun _ => 1) time) ≤ angular

/-- Both retained magnitude ceilings are nonnegative by their original initial clock bounds. -/
public theorem AngularBounds.nonnegative {native : Side chart side} (saved : AngularBounds native metric) :
    0 ≤ saved.speed ∧ 0 ≤ saved.angular := by
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  have initial := saved.paid connection native.direction 0 (Basic.le_refl _) (by decide +kernel)
  exact ⟨(Arithmetic.abs_nonneg_direct _).trans initial.1, (Arithmetic.abs_nonneg_direct _).trans initial.2⟩

attribute [local irreducible] Boundary.image GraphStrip.forward Boundary.clock in
/-- Derive the side coefficients from the original metric admission and the native curve jets.

A physical enclosing box supplies the coefficient and derivative ceilings.
The original native velocity and acceleration ceilings supply the only
geometric magnitude inputs. The original tangent floor comes from the
nonzero signed horizontal width or the constant endpoint fibre.
-/
@[noinline] public def angularBounds (native : Side chart side)
    (admission : MetricAdmission strip metric) (ambient : Box)
    (enclosed : ∀ point, strip.Contains point → ambient.Contains ⟨point.x, point.y⟩)
    (inOriginal : ∀ point, chart.Contains point → strip.Contains point)
    (regular : chart.Regular) (proper : chart.horizontal.lower < chart.horizontal.upper)
    (expressions : RationalMap.Expressions chart.forward)
    (velocityUpper accelerationUpper : Rational)
    (jets : ∀ (prepared : Prepared native.differential.tangentCurve 0 1) time, 0 ≤ time → time ≤ 1 →
      Fraction.abs (prepared.chartPoint time).x ≤ velocityUpper ∧
      Fraction.abs (prepared.chartPoint time).y ≤ velocityUpper ∧
      Fraction.abs (prepared.chartTangent time).x ≤ accelerationUpper ∧
      Fraction.abs (prepared.chartTangent time).y ≤ accelerationUpper) : AngularBounds native metric := by
  let coefficients := admission.angularCeilings ambient enclosed
  let tangentFloor := tangentSquaredFloor chart side
  let magnitude := Frame.nativeAngularMagnitude coefficients.row coefficients.derivative
    coefficients.determinantDerivative velocityUpper accelerationUpper tangentFloor admission.firstLower
    admission.determinantLower coefficients.trace
  refine ⟨2 * (velocityUpper * coefficients.determinantDerivative), magnitude, ?_⟩
  intro partials connection prepared time lower upper
  let point := (Boundary.image chart side).eval ⟨time, 0⟩
  have inside := inOriginal point (image_mem regular time lower upper)
  have admitted := admission.admitted point inside
  let data := Field.Differential.ofPoint partials point admitted
  let velocity := prepared.chartPoint time
  let acceleration := prepared.chartTangent time
  have metricBounds := coefficients.paid data inside
  have originalVelocity : velocity =
      ⟨(native.differential.tangent time).re, (native.differential.tangent time).im⟩ :=
    let read := native.differential.tangentCurve_point time
    Point.ext (congrArg Canonical.re read) (congrArg Canonical.im read)
  have nativeFloor := native.tangentSquaredFloor_le regular expressions time lower upper
  dsimp only at nativeFloor
  have tangent : tangentFloor ≤ velocity.x ^ 2 + velocity.y ^ 2 := by
    rw [originalVelocity]
    exact nativeFloor
  have supplied := jets prepared time lower upper
  have actual := Frame.nativeAngularMagnitude_le data velocity acceleration coefficients.row coefficients.derivative
    coefficients.determinantDerivative velocityUpper accelerationUpper tangentFloor admission.firstLower
    admission.determinantLower coefficients.trace (tangentSquaredFloor_pos regular proper side)
    admission.first.property.1 admission.determinant.property.1 tangent
    (admission.first.property.2 point inside) (admission.determinant.property.2 point inside)
    metricBounds.2.2.2 metricBounds.1 metricBounds.2.1 metricBounds.2.2.1
    ⟨supplied.1, supplied.2.1⟩ ⟨supplied.2.2.1, supplied.2.2.2⟩
  dsimp only at actual
  have pointRead := native.line.point time (image_defined (side := side) regular time lower upper)
  have pointOriginal : (⟨(native.curve.point time).re, (native.curve.point time).im⟩ : Point Rational) = point :=
    Point.ext (congrArg Canonical.re pointRead) (congrArg Canonical.im pointRead)
  have angle := native.angularCoefficient_eq_eta prepared.differential connection (fun _ => 1) time
    point pointOriginal admitted (native.tangent_ne_zero regular proper expressions time lower upper)
  dsimp only at angle
  have velocityX : velocity.x = (native.differential.tangent time).re := congrArg Point.x originalVelocity
  have velocityY : velocity.y = (native.differential.tangent time).im := congrArg Point.y originalVelocity
  rw [← originalVelocity, ← velocityX, ← velocityY, Fraction.Field.one_mul] at angle
  constructor
  · dsimp only [determinantSpeed]
    rw [data.determinant_derivative 0, data.determinant_derivative 1]
    exact actual.1
  · rw [angle]
    exact actual.2

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat} {metric : Field}

/-- Compute both native angular and determinant speed bounds before selecting the auxiliary period grid.

The uncut preparation supplies the original directed side jets and
positive geometric floors. The selected metric's checked admission and
physical box supply all metric magnitudes.
-/
@[noinline] public def uncutAngularBounds (checked : Prepared strip cuts depth)
    (admission : MetricAdmission strip metric) (ambient : Box)
    (enclosed : ∀ point, strip.Contains point → ambient.Contains ⟨point.x, point.y⟩)
    (side : Boundary.Index) :
    Boundary.Side.AngularBounds ((Boundary.ofSlab checked.uncut checked.uncutCell).get side) metric :=
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let native := (Boundary.ofSlab whole only).get side
  let jets := Boundary.Side.uncutJetBounds checked side
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  native.angularBounds admission ambient enclosed checked.uncut_contains (whole.regularAt only) proper
    (RationalMap.Expressions.ofMap chart.forward) jets.velocity jets.acceleration jets.bound

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared
