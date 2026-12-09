module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Jet
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Period
public import Purelib.Geometry.Plane.Metric.Turning.Period
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Tactic.Ring

/-! # Canonical coframe of the original sewn edge jets -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Field Gram)
open Field (DeterminantFactor)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedAngularCoefficient angularCoefficient_relativeError_le)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame (Image)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → DirectionPreparation
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {corner : Corner layout.triangulation} {metric : Field} {density : RationalFunction 2}

/-- Prepare the actual tangent direction with the already retained derivative of that same curve. -/
@[expose] public def tangentSource (jet : EdgeJet layout corner) : DirectionPreparation jet.first.tangentCurve 0 1 :=
  DirectionPreparation.ofDifferential jet.second 0 1

/-- The original tangent preparation reads exactly the already stored physical velocity at its own clock. -/
public theorem tangentSource_point (jet : EdgeJet layout corner) (time : Rational) :
    jet.tangentSource.chartPoint time = ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩ := by
  exact Point.ext (congrArg Canonical.re (jet.first.tangentCurve_point time))
    (congrArg Canonical.im (jet.first.tangentCurve_point time))

/-- The same tangent preparation reads the already stored physical acceleration at its own clock. -/
public theorem tangentSource_tangent (jet : EdgeJet layout corner) (time : Rational) :
    jet.tangentSource.chartTangent time = ⟨(jet.second.tangent time).re, (jet.second.tangent time).im⟩ := by
  change (⟨(jet.tangentSource.differential.tangent time).re,
    (jet.tangentSource.differential.tangent time).im⟩ : Point Rational) = _
  have original : jet.tangentSource.differential = jet.second :=
    DirectionPreparation.ofDifferential_differential _ _ _
  rw [original]

attribute [local irreducible] GraphStrip.forward in
/-- The map's coordinate derivative is the derivative of this same stored occurrence at its original clock. -/
public theorem clockVelocity (jet : EdgeJet layout corner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let map := layout.edgeMap corner
    let parameter : Point Rational := ⟨time, 0⟩
    (⟨(map.x.derivative 0).eval (environment parameter),
      (map.y.derivative 0).eval (environment parameter)⟩ : Point Rational) =
      jet.tangentSource.chartPoint time := by
  rcases jet with ⟨curve, original, differential, acceleration⟩
  cases original
  let map := layout.edgeMap corner
  have defined := layout.edgeMap_defined corner time lower upper
  have read := (layout.edgeLine corner).tangent_of_partials differential (RationalMap.FirstDerivatives.ofMap map)
    (RationalMap.FirstDerivatives.ofMap_equations map) time defined
  rw [RationalMap.FirstDerivatives.ofMap_get map 0 0, RationalMap.FirstDerivatives.ofMap_get map 0 1,
    Point.environment_zero, Point.environment_one] at read
  have original := (differential.tangentCurve_point time).trans read
  exact Point.ext (congrArg Canonical.re original).symm (congrArg Canonical.im original).symm

/-- Apply the actual canonical metric coframe to this same original varying tangent. -/
@[expose] public def frame (jet : EdgeJet layout corner) (metric : Field) (density : RationalFunction 2) :
    Image metric density (layout.edgeMap corner) jet.tangentSource :=
  Image.prepare metric density (layout.edgeMap corner) jet.tangentSource

/-- The original edge quotient and its original map read the same position. -/
public theorem point_eq_map (jet : EdgeJet layout corner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(jet.curve.point time).re, (jet.curve.point time).im⟩ : Point Rational) =
      (layout.edgeMap corner).eval ⟨time, 0⟩ := by
  have read := EdgeJet.point layout corner jet time lower upper
  exact (Point.ext (congrArg Canonical.re read) (congrArg Canonical.im read)).trans
    (layout.edgeMap_eval corner time lower upper).symm

/-- The exact framed coefficient compares with the original sewn angular coefficient at the same tag.

The native quotient map and both derivatives belong to this same directed
occurrence. Both residuals read the supplied density, evaluated at the same
original point as its sampled metric.
-/
public theorem frame_angular_error_le (jet : EdgeJet layout corner) {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((layout.edgeMap corner).eval ⟨time, 0⟩))
    (densityDefined : density.Defined (environment ((layout.edgeMap corner).eval ⟨time, 0⟩)))
    (nonzero : jet.first.tangent time ≠ 0) (derivativeError squareError : Rational) :
    let point := (layout.edgeMap corner).eval ⟨time, 0⟩
    let velocity : Point Rational := ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩
    let data := Field.Differential.ofPoint partials point admitted
    let d := data.form.determinant
    let dTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    let scale := density.eval (environment point)
    let scaleTangent := velocity.x * (density.derivative 0).eval (environment point) +
      velocity.y * (density.derivative 1).eval (environment point)
    weight d = scale → 0 < scale →
    Fraction.abs (scaleTangent - scale * (dTangent / (2 * d))) ≤ derivativeError →
    Fraction.abs (scale * scale - d) ≤ squareError →
    Fraction.abs (((jet.frame metric density).direction.turningCoefficient 1 time).re -
        weightedAngularCoefficient jet.first jet.second connection weight time) ≤
      (derivativeError + Fraction.abs (weightedAngularCoefficient jet.first jet.second connection (fun _ => 1) time) *
        squareError) / scale := by
  let direction := jet.frame metric density
  let point := (layout.edgeMap corner).eval ⟨time, 0⟩
  let velocity : Point Rational := ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩
  let data := Field.Differential.ofPoint partials point admitted
  let scale := density.eval (environment point)
  let scaleTangent := velocity.x * (density.derivative 0).eval (environment point) +
    velocity.y * (density.derivative 1).eval (environment point)
  dsimp only
  intro weighted scalePositive derivativePaid squarePaid
  have defined := jet.first.tangentCurve_defined time (jet.defined time lower upper)
  have read := direction.turningCoefficient_of_curve_domains rfl time defined
    (layout.edgeMap_defined corner time lower upper) admitted data densityDefined (jet.clockVelocity time lower upper)
  dsimp only at read
  rw [jet.tangentSource_point time, jet.tangentSource_tangent time] at read
  change Fraction.abs ((direction.direction.turningCoefficient 1 time).re -
      weightedAngularCoefficient jet.first jet.second connection weight time) ≤ _
  rw [read]
  exact angularCoefficient_relativeError_le jet.first jet.second connection weight time point
    (jet.point_eq_map time lower upper) admitted nonzero scale scaleTangent scalePositive derivativeError squareError
    weighted derivativePaid squarePaid

/-- The derived rational coframe uses the same Gram direction at the original point and tangent.

In particular this readback also applies at both endpoints, where the
nearby corner must use the same selected metric and Euclidean quarter.
-/
public theorem calibratedFrame_position (jet : EdgeJet layout corner) {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials) (grid : Quadrature) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((layout.edgeMap corner).eval ⟨time, 0⟩)) :
    let point := (layout.edgeMap corner).eval ⟨time, 0⟩
    let velocity : Point Rational := ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩
    let density := calibratedDensity metric grid (grid.read 1)
    (jet.frame metric density).direction.position 1 time =
      (metric.formAt point).calibratedDirection grid ⟨1, 0⟩ velocity := by
  let point := (layout.edgeMap corner).eval ⟨time, 0⟩
  let velocity : Point Rational := ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩
  let density := calibratedDensity metric grid (grid.read 1)
  let framed := jet.frame metric density
  let form := metric.formAt point
  have densityRead := calibratedDensity_readings connection grid (grid.read 1) point admitted 0
  have defined := jet.first.tangentCurve_defined time (jet.defined time lower upper)
  have pointRead := (framed.point_of_domains time defined
    (layout.edgeMap_defined corner time lower upper) admitted densityRead.1).2
  let matrix := Matrix.RationalFunctions.eval (environment point) (DeterminantFactor.frameExpressions metric density)
  have read : framed.action.horizontal.curve.point time =
      ⟨(transform matrix velocity).x, (transform matrix velocity).y⟩ := by
    exact pointRead.trans (congrArg (fun direction : Point Rational =>
      (⟨(transform matrix direction).x, (transform matrix direction).y⟩ : Canonical)) (jet.tangentSource_point time))
  have matrixRead : matrix =
      ⟨form.matrix.a, form.matrix.b, 0, grid.density form.determinant / grid.read 1⟩ := by
    apply Matrix.ext
    · rfl
    · rfl
    · exact RationalFunction.eval_constant _ _
    · change density.eval (environment point) = _
      rw [densityRead.2.1, Fraction.Field.div_eq_mul_inv_direct]
      ring1
  have formRead : (⟨(transform matrix velocity).x, (transform matrix velocity).y⟩ : Pair Rational 1) =
      form.calibratedDirection grid ⟨1, 0⟩ velocity := by
    rw [matrixRead]
    apply Pair.ext <;>
      dsimp only [transform, Gram.calibratedDirection, Gram.turn, Gram.pairing, Point.Determinant.positionDeterminant]
    · ring1
    · ring1
  exact (Pair.ext (congrArg Canonical.re read) (congrArg Canonical.im read)).trans formRead

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet
