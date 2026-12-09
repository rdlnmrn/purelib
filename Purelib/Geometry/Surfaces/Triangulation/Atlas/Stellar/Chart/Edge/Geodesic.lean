module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge
public import Purelib.Geometry.Plane.Metric.Field.Admission
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Metric.Field.Denominator
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Period
import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Uniform geodesic coefficient bounds on the original directed affine edge -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (covariantTurningExpression)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {metric : Field} {partials : Field.Expressions metric}

/-- The actual unweighted covariant geodesic coefficient on the original affine unit clock. -/
@[expose] public def edgeCovariantCoefficient (triangle : Triangle)
    (connection : Connection.Expressions metric partials) (position : Fin 3) (time : Rational) : Rational :=
  let direction := triangle.edgeDirection position
  covariantTurningExpression connection (triangle.edge position time) direction direction ⟨0, 0⟩

/-- The original affine geodesic coefficient weighted by the supplied determinant period grid. -/
@[expose] public def edgeGeodesicCoefficient (triangle : Triangle)
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (position : Fin 3) (time : Rational) : Rational :=
  grid.density (metric.formAt (triangle.edge position time)).determinant *
    triangle.edgeCovariantCoefficient connection position time

set_option genInjectivity false in
/-- Nonnegativity, pointwise magnitude and unit-clock secant laws for `EdgeGeodesicBounds`. -/
public structure EdgeGeodesicBoundsLaws (triangle : Triangle)
    (connection : Connection.Expressions metric partials) (position : Fin 3)
    (coefficientUpper determinantUpper : Rational) (weighted : Horner) : Prop where
  /-- The unweighted absolute bound is nonnegative. -/
  coefficientNonnegative : 0 ≤ coefficientUpper
  /-- The determinant bound is nonnegative. -/
  determinantNonnegative : 0 ≤ determinantUpper
  /-- The weighted absolute bound is nonnegative. -/
  magnitudeNonnegative : 0 ≤ weighted.value
  /-- The weighted secant slope is nonnegative. -/
  slopeNonnegative : 0 ≤ weighted.slope
  /-- The original unweighted coefficient fits its absolute bound on the unit clock. -/
  coefficient_le : ∀ time, 0 ≤ time → time ≤ 1 →
    Fraction.abs (triangle.edgeCovariantCoefficient connection position time) ≤ coefficientUpper
  /-- The original physical determinant fits its bound on the unit clock. -/
  determinant_le : ∀ time, 0 ≤ time → time ≤ 1 →
    (metric.formAt (triangle.edge position time)).determinant ≤ determinantUpper
  /-- The actual weighted coefficient fits the common bound at every period grid. -/
  magnitude : ∀ (grid : Quadrature) (time : Rational), 0 ≤ time → time ≤ 1 →
    Fraction.abs (triangle.edgeGeodesicCoefficient connection grid position time) ≤ weighted.value
  /-- The actual weighted secants fit the common slope at every period grid. -/
  secant : ∀ (grid : Quadrature) (first last : Rational), 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
    Fraction.abs (triangle.edgeGeodesicCoefficient connection grid position first -
      triangle.edgeGeodesicCoefficient connection grid position last) ≤
      weighted.slope * Fraction.abs (first - last)

set_option genInjectivity false in
/-- Uniform bounds for the original quotient, determinant and weighted geodesic coefficient.

The quotient and determinant ceilings apply along the actual directed
unit edge. The weighted magnitude and unit-clock slope are independent
of the selected period grid.
-/
public structure EdgeGeodesicBounds (triangle : Triangle)
    (connection : Connection.Expressions metric partials) (position : Fin 3) where
  /-- The upper bound on the absolute unweighted covariant coefficient. -/
  coefficientUpper : Rational
  /-- The upper bound on the original positive determinant. -/
  determinantUpper : Rational
  /-- The upper bounds on absolute weighted readings and unit-clock secants. -/
  weighted : Horner
  /-- Nonnegativity, pointwise magnitude and unit-clock secant laws for the retained bounds. -/
  laws : EdgeGeodesicBoundsLaws triangle connection position coefficientUpper determinantUpper weighted

namespace EdgeGeodesicBounds

variable {triangle : Triangle} {connection : Connection.Expressions metric partials} {position : Fin 3}

/-- The unweighted absolute bound is nonnegative. -/
public theorem coefficientNonnegative (bounds : triangle.EdgeGeodesicBounds connection position) :
    0 ≤ bounds.coefficientUpper :=
  bounds.laws.coefficientNonnegative

/-- The determinant bound is nonnegative. -/
public theorem determinantNonnegative (bounds : triangle.EdgeGeodesicBounds connection position) :
    0 ≤ bounds.determinantUpper :=
  bounds.laws.determinantNonnegative

/-- The weighted absolute bound is nonnegative. -/
public theorem magnitudeNonnegative (bounds : triangle.EdgeGeodesicBounds connection position) :
    0 ≤ bounds.weighted.value :=
  bounds.laws.magnitudeNonnegative

/-- The weighted secant slope is nonnegative. -/
public theorem slopeNonnegative (bounds : triangle.EdgeGeodesicBounds connection position) :
    0 ≤ bounds.weighted.slope :=
  bounds.laws.slopeNonnegative

/-- The original unweighted coefficient fits its absolute bound on the unit clock. -/
public theorem coefficient_le (bounds : triangle.EdgeGeodesicBounds connection position) :
    ∀ time, 0 ≤ time → time ≤ 1 →
      Fraction.abs (triangle.edgeCovariantCoefficient connection position time) ≤ bounds.coefficientUpper :=
  bounds.laws.coefficient_le

/-- The original physical determinant fits its bound on the unit clock. -/
public theorem determinant_le (bounds : triangle.EdgeGeodesicBounds connection position) :
    ∀ time, 0 ≤ time → time ≤ 1 →
      (metric.formAt (triangle.edge position time)).determinant ≤ bounds.determinantUpper :=
  bounds.laws.determinant_le

/-- The actual weighted coefficient fits the common bound at every period grid. -/
public theorem magnitude (bounds : triangle.EdgeGeodesicBounds connection position) :
    ∀ (grid : Quadrature) (time : Rational), 0 ≤ time → time ≤ 1 →
      Fraction.abs (triangle.edgeGeodesicCoefficient connection grid position time) ≤ bounds.weighted.value :=
  bounds.laws.magnitude

/-- The actual weighted secants fit the common slope at every period grid. -/
public theorem secant (bounds : triangle.EdgeGeodesicBounds connection position) :
    ∀ (grid : Quadrature) (first last : Rational), 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      Fraction.abs (triangle.edgeGeodesicCoefficient connection grid position first -
        triangle.edgeGeodesicCoefficient connection grid position last) ≤
        bounds.weighted.slope * Fraction.abs (first - last) :=
  bounds.laws.secant

end EdgeGeodesicBounds

/-- Original affine-clock displacement multiplies the largest coordinate speed by the clock difference. -/
private theorem edgeDistance_le (triangle : Triangle) (position : Fin 3) (first last : Rational) :
    max (Fraction.abs ((triangle.edge position first).x - (triangle.edge position last).x))
      (Fraction.abs ((triangle.edge position first).y - (triangle.edge position last).y)) ≤
      max (Fraction.abs (triangle.edgeDirection position).x) (Fraction.abs (triangle.edgeDirection position).y) *
        Fraction.abs (first - last) := by
  let direction := triangle.edgeDirection position
  rw [triangle.edge_ray position first, triangle.edge_ray position last]
  dsimp only [RationalMap.Affine.rayPoint]
  have x : (triangle.vertex position).x + first * direction.x -
      ((triangle.vertex position).x + last * direction.x) = direction.x * (first - last) := by ring1
  have y : (triangle.vertex position).y + first * direction.y -
      ((triangle.vertex position).y + last * direction.y) = direction.y * (first - last) := by ring1
  rw [x, y, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
  exact Basic.max_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _) (Arithmetic.abs_nonneg_direct _))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right _ _) (Arithmetic.abs_nonneg_direct _))

/-- Compute the bounds from an original admitted metric domain that covers the actual unit edge.

Both original quotient bounds use the retained admission on that domain
and its physical enclosure. The determinant period contributes its
common positive-band slope. The original directed edge converts the
physical coordinate slope to the actual unit clock.
-/
@[noinline] public def edgeGeodesicBoundsOn (triangle : Triangle) {domain : Point Rational → Prop}
    (admission : metric.Admission domain) (connection : Connection.Expressions metric partials)
    (position : Fin 3) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩)
    (contains : ∀ time, 0 ≤ time → time ≤ 1 → domain (triangle.edge position time)) :
    triangle.EdgeGeodesicBounds connection position := by
  let direction := triangle.edgeDirection position
  let source := admission.affineGeodesicQuotient connection direction (triangle.edgeDirection_ne_zero position)
    ambient enclosed
  let tagged (tag : Canonical) := domain ⟨tag.re, tag.im⟩
  let taggedEnclosed (tag : Canonical) (inside : tagged tag) : ambient.Contains tag :=
    enclosed ⟨tag.re, tag.im⟩ inside
  let determinantFloor := admission.determinantDenominator
  let determinantBounds := Box.AbsoluteBoundsOn.ofQuotient metric.determinant ambient tagged taggedEnclosed
    determinantFloor.val determinantFloor.property.1 (fun tag inside => determinantFloor.property.2 _ inside)
  let coefficientBounds := Box.AbsoluteBoundsOn.ofQuotient source.val.1 ambient tagged taggedEnclosed
    source.val.2.val source.val.2.property.1 (fun tag inside => source.val.2.property.2 _ inside)
  have determinantRead (tag : Canonical) (inside : tagged tag) :
      metric.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) =
        (metric.formAt ⟨tag.re, tag.im⟩).determinant := by
    rw [← connection.determinant_eq]
    exact connection.determinant_eval _ (admission.defined _ inside)
  have determinantLower (tag : Canonical) (inside : tagged tag) :
      admission.determinantLower ≤ metric.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) := by
    rw [determinantRead tag inside]
    exact admission.determinant.property.2 _ inside
  let calibrated (grid : Quadrature) := GraphStrip.periodDensityBoundsOn grid determinantBounds coefficientBounds
    admission.determinantLower admission.determinant.property.1 determinantLower
  let base := calibrated (Quadrature.build 0)
  have sameBounds (grid : Quadrature) : (calibrated grid).val = base.val :=
    GraphStrip.periodDensityBoundsOn_grid_data grid (Quadrature.build 0) determinantBounds coefficientBounds
      admission.determinantLower admission.determinant.property.1 determinantLower
  let speed := max (Fraction.abs direction.x) (Fraction.abs direction.y)
  have speedNonnegative : 0 ≤ speed := (Arithmetic.abs_nonneg_direct _).trans (Basic.le_max_left _ _)
  let tag (time : Rational) : Canonical :=
    let point := triangle.edge position time
    ⟨point.x, point.y⟩
  have covered (time : Rational) (lo : 0 ≤ time) (hi : time ≤ 1) : tagged (tag time) :=
    contains time lo hi
  have coefficientRead (time : Rational) (inside : tagged (tag time)) :
      source.val.1.eval (environment (triangle.edge position time)) =
        triangle.edgeCovariantCoefficient connection position time :=
    source.property _ inside
  have readback (grid : Quadrature) (time : Rational) (inside : tagged (tag time)) :
      GraphStrip.periodDensity grid
        (fun sample => metric.determinant.eval (environment (⟨sample.re, sample.im⟩ : Point Rational)))
        (fun sample => source.val.1.eval (environment (⟨sample.re, sample.im⟩ : Point Rational))) (tag time) =
        triangle.edgeGeodesicCoefficient connection grid position time := by
    dsimp only [GraphStrip.periodDensity, edgeGeodesicCoefficient]
    have raw := coefficientRead time inside
    change source.val.1.eval (environment (triangle.edge position time)) * _ = _
    rw [determinantRead _ inside, raw]
    exact Fraction.Field.mul_comm _ _
  refine ⟨coefficientBounds.val.value, determinantBounds.val.value,
    ⟨base.val.value, base.val.slope * speed⟩,
    ⟨coefficientBounds.property.1, determinantBounds.property.1,
      base.property.1, Arithmetic.mul_nonneg_direct base.property.2.1 speedNonnegative, ?_, ?_, ?_, ?_⟩⟩
  · intro time lo hi
    have inside := covered time lo hi
    have paid := coefficientBounds.magnitude (tag time) inside
    change Fraction.abs (source.val.1.eval (environment (triangle.edge position time))) ≤ _ at paid
    rw [coefficientRead time inside] at paid
    exact paid
  · intro time lo hi
    have inside := covered time lo hi
    have paid := determinantBounds.magnitude (tag time) inside
    change Fraction.abs (metric.determinant.eval (environment
      (⟨(tag time).re, (tag time).im⟩ : Point Rational))) ≤ _ at paid
    rw [determinantRead _ inside, Bounds.Abs.abs_of_nonnegative (admission.determinant.property.1.le.trans
      (admission.determinant.property.2 (triangle.edge position time) inside))] at paid
    exact paid
  · intro grid time lo hi
    have inside := covered time lo hi
    have paid := (calibrated grid).magnitude (tag time) inside
    rw [readback grid time inside, sameBounds grid] at paid
    exact paid
  · intro grid first last firstLower firstUpper lastLower lastUpper
    have firstInside := covered first firstLower firstUpper
    have lastInside := covered last lastLower lastUpper
    have paid := (calibrated grid).secant (tag first) (tag last) firstInside lastInside
    rw [readback grid first firstInside, readback grid last lastInside, sameBounds grid] at paid
    exact paid.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (triangle.edgeDistance_le position first last) base.property.2.1).trans_eq
        (Fraction.Field.mul_assoc _ _ _).symm)

/-- Compute the same original edge bounds from an admission over its whole closed triangle. -/
public def edgeGeodesicBounds (triangle : Triangle)
    (admission : metric.Admission triangle.Contains) (connection : Connection.Expressions metric partials)
    (position : Fin 3) : triangle.EdgeGeodesicBounds connection position :=
  triangle.edgeGeodesicBoundsOn admission connection position triangle.enclosure
    triangle.enclosed (triangle.edge_contains position)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
