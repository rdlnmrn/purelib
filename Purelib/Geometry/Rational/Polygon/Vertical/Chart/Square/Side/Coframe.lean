module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Clock
public import Purelib.Geometry.Plane.Metric.Field.Angular
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Bounds
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Jet
import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.SideBounds

/-! # The original metric coframe on the actual polygon square side jets -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide.Jets

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Frame (Image)
open Purelib.Geometry.Triangles.Crossing
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {loops : List (List (Point Rational))}
variable {polygon : Vertical.Prepared loops} {triangles : Triangles polygon}
variable {surface : triangles.Surface} {side : SquareSide triangles}

/-- Adopt the existing exact original quotient jet as the prepared moving tangent. -/
@[expose] def tangentSource (jets : side.Jets surface) : Turning.Prepared jets.first.tangentCurve 0 1 :=
  Turning.Prepared.ofDifferential jets.second 0 1

/-- The original selected metric coframe acts on the exact original side clock and tangent. -/
def coframe (jets : side.Jets surface) (metric : Field) (grid : Quadrature) :
    Image metric (calibratedDensity metric grid (grid.read 1)) (side.positionMap surface) jets.tangentSource :=
  Image.prepare _ _ _ _

/-- Each coframe base point is in the exact closed physical image of the original square. -/
theorem position_mem (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    surface.squareImage side.1 ((side.positionMap surface).eval ⟨time, 0⟩) := by
  rw [side.positionMap_eval surface jets time low high, jets.point time low high,
    side.physicalPoint_eq surface time low high]
  exact ⟨side.nativePoint time, side.nativePoint_mem time low high, rfl⟩

/-- The original retained metric is admitted at the same actual coframe base point. -/
theorem admitted (jets : side.Jets surface) {metric : Field}
    (admission : metric.Admission (surface.squareImage side.1))
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    metric.Admitted ((side.positionMap surface).eval ⟨time, 0⟩) :=
  admission.admitted _ (jets.position_mem time low high)

/-- The retained quotient curve's original unit clock is entirely defined. -/
theorem curveDefined (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    jets.curve.denominatorAt time ≠ 0 := by
  rw [jets.curve_eq]
  exact side.curve_defined surface time low high

/-- The original tangent quotient is defined at every original unit clock tag. -/
theorem tangentDefined (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    jets.first.tangentCurve.denominatorAt time ≠ 0 :=
  jets.first.tangentCurve_defined time (jets.curveDefined time low high)

/-- The first original projective jet does not vanish on its retained unit clock. -/
theorem tangentNonzero (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    jets.first.tangent time ≠ 0 := by
  let chart := RationalMap.Expressions.ofMap (surface.squareMap side.1)
  have first := (jets.tangent time low high).trans (side.physicalVelocity_eq surface chart time low high)
  intro zero
  exact side.velocity_nonzero surface chart time low high (first.symm.trans (congrArg Chain.point zero))

/-- Read the retained moving coframe's exact Euclidean angular coefficient at the original clock.

The coframe, metric row derivative, scale derivative and retained
physical first and second jets all use the same actual position.
-/
theorem coframeCoefficient (jets : side.Jets surface) {metric : Field}
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (admission : metric.Admission (surface.squareImage side.1))
    (grid : Quadrature) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    let point := (side.positionMap surface).eval ⟨time, 0⟩
    let data := Field.Differential.ofPoint partials point (jets.admitted admission time low high)
    let velocity := Chain.point (jets.first.tangent time)
    let derivative := Chain.point (jets.second.tangent time)
    let row := data.form.matrix
    let first := data.firstVariation velocity
    let density := calibratedDensity metric grid (grid.read 1)
    let scale := density.eval (environment point)
    let slope := velocity.x * (density.derivative 0).eval (environment point) +
      velocity.y * (density.derivative 1).eval (environment point)
    let reframed : Pair Rational 1 := ⟨row.a * velocity.x + row.b * velocity.y, scale * velocity.y⟩
    let tangent : Pair Rational 1 := ⟨first.a * velocity.x + first.b * velocity.y +
      (row.a * derivative.x + row.b * derivative.y), scale * derivative.y + slope * velocity.y⟩
    ((jets.coframe metric grid).direction.turningCoefficient 1 time).re = Differential.eta reframed tangent := by
  let point := (side.positionMap surface).eval ⟨time, 0⟩
  let admitted := jets.admitted admission time low high
  let data := Field.Differential.ofPoint partials point admitted
  have clock := side.positionMap_velocity surface jets time low high
  have tangent : jets.tangentSource.chartPoint time = Chain.point (jets.first.tangent time) :=
    congrArg Chain.point (jets.first.tangentCurve_point time)
  have rate : jets.tangentSource.chartTangent time = Chain.point (jets.second.tangent time) := rfl
  have density := (calibratedDensity_readings connection grid (grid.read 1) point admitted 0).1
  have exactRead := (jets.coframe metric grid).turningCoefficient_of_curve_domains rfl time
    (jets.tangentDefined time low high) (side.positionMap_defined surface time low high) admitted data density
    (clock.trans tangent.symm)
  dsimp only at exactRead ⊢
  rw [tangent, rate] at exactRead
  exact exactRead

/-- The original physical affine ray controls both original coordinate speeds. -/
def directionMagnitude (surface : triangles.Surface) (side : SquareSide triangles) : Rational :=
  let direction := side.direction surface
  max (Fraction.abs direction.x) (Fraction.abs direction.y)

/-- The original moving determinant and native angle have uniform exact rational rates.

The metric coefficient ceilings and actual squared velocity floor bound
the same two geometric jets on every original side clock.
-/
theorem angularBounds (jets : side.Jets surface) {metric : Field}
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (admission : metric.Admission (surface.squareImage side.1))
    (ceilings : admission.AngularCeilings) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    let point := (side.positionMap surface).eval ⟨time, 0⟩
    let velocity := Chain.point (jets.first.tangent time)
    let speed := velocity.x * (metric.determinant.derivative 0).eval (environment point) +
      velocity.y * (metric.determinant.derivative 1).eval (environment point)
    let bound := directionMagnitude surface side
    let native := weightedAngularCoefficient jets.first jets.second connection (fun _ => 1) time
    Fraction.abs speed ≤ 2 * ((9 * bound) * ceilings.determinantDerivative) ∧
      Fraction.abs native ≤ Frame.nativeAngularMagnitude ceilings.row ceilings.derivative ceilings.determinantDerivative
        (9 * bound) (108 * bound) (side.tangentFloor surface) admission.firstLower admission.determinantLower
        ceilings.trace := by
  let point := (side.positionMap surface).eval ⟨time, 0⟩
  let admitted := jets.admitted admission time low high
  let data := Field.Differential.ofPoint partials point admitted
  let velocity := Chain.point (jets.first.tangent time)
  let acceleration := Chain.point (jets.second.tangent time)
  let bound := directionMagnitude surface side
  let inside := jets.position_mem time low high
  have coefficientBounds := ceilings.paid data inside
  have source := jets.derivativeMagnitude time low high
  have first : admission.firstLower ≤ data.form.matrix.a := by
    rw [data.form_eq]
    exact admission.first.property.2 point inside
  have determinant : admission.determinantLower ≤ data.form.determinant := by
    rw [data.form_eq]
    exact admission.determinant.property.2 point inside
  have original := Frame.nativeAngularMagnitude_le data velocity acceleration ceilings.row ceilings.derivative
    ceilings.determinantDerivative (9 * bound) (108 * bound) (side.tangentFloor surface) admission.firstLower
    admission.determinantLower ceilings.trace (side.tangentFloor_positive surface) admission.first.property.1
    admission.determinant.property.1 (jets.tangentFloor_le time low high) first determinant coefficientBounds.2.2.2
    coefficientBounds.1 coefficientBounds.2.1 coefficientBounds.2.2.1 ⟨source.1, source.2.1⟩
    ⟨source.2.2.1, source.2.2.2⟩
  have angular := weightedAngularCoefficient_eq_eta jets.first jets.second connection (fun _ => 1) time
    point (side.positionMap_eval surface jets time low high).symm admitted (jets.tangentNonzero time low high)
  have speed_eq := congrArg₂ (fun first last => velocity.x * first + velocity.y * last)
    (data.determinant_derivative 0) (data.determinant_derivative 1)
  have angularPaid := original.2
  have angular_eq := angular.trans (Fraction.Field.one_mul _)
  let native := weightedAngularCoefficient jets.first jets.second connection (fun _ => 1) time
  constructor
  · change Fraction.abs (velocity.x * (metric.determinant.derivative 0).eval (environment point) +
      velocity.y * (metric.determinant.derivative 1).eval (environment point)) ≤ _
    exact (congrArg Fraction.abs speed_eq).trans_le original.1
  · change Fraction.abs native ≤ _
    exact (congrArg Fraction.abs angular_eq).trans_le angularPaid

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide.Jets

end
