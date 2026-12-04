module

import Purelib.Geometry.Space.Sphere.Equator
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Winding
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Lifted

/-!
# Original equatorial parallel transport with retained sphere frame winding

The original four-quarter bank supplies the same curve and derivative
caches to the parallel field and independent frame-winding construction.
The actual original curved-cell regions are retained. The projected loop
return is the identity while the same geometry retains its signed frame
charge separately; no curvature integral is defined from either reading.
-/

namespace TestPurelib.Geometry.SphereParallel

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane

/-- The original stored four-quarter coefficient bank is constructed once. -/
private def boundaries : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- The original actual source derivatives are computed once from those same stored curves. -/
private def sourceDifferentials := Sector.Boundaries.Differentials.ofCurves boundaries

/-- The original preparations adopt those actual supplied source derivative caches. -/
private def preparations := Sector.Boundaries.Preparations.ofDifferentials sourceDifferentials

/-- Materialize the four actual longitude curves before constructing their derivative entries. -/
private def longitudeCurves : DependentVector (fun _ : Quadrant => RationalCurve) :=
  DependentVector.ofFn (fun index => (boundaries.curve index 1).scale
    Purelib.Data.Gaussian.Constants.imaginaryUnit)

/-- Each actual stored longitude curve is the indicated rotation of its same original source curve. -/
private theorem longitudeCurves_eq (index : Quadrant) :
    longitudeCurves.get index = (boundaries.curve index 1).scale
      Purelib.Data.Gaussian.Constants.imaginaryUnit := DependentVector.ofFn_get _ index

/-- Each longitude derivative consumes its actual retained curve entry. -/
private def longitudeDifferentials : DependentVector (fun index : Quadrant =>
    Differential (longitudeCurves.get index)) :=
  DependentVector.ofFn (fun index => Differential.ofCurve (longitudeCurves.get index))

/-- The latitude field retains the actual original constant-segment curve once. -/
private def latitudeCurve : RationalCurve := Line.segment 1 1

/-- Its actual derivative cache is shared by every original quarter. -/
private def latitudeDifferential : Differential latitudeCurve := Differential.ofCurve latitudeCurve

/-- The original sphere metric's actual expression bank is shared by the equatorial connection clients. -/
private def metricExpressions := Field.Expressions.ofMetric Stereographic.metric

/-- The supplied actual source point indexes its original metric differential and inverse caches. -/
private def metricData (index : Quadrant) (time : Rational) :=
  Field.Differential.ofPoint metricExpressions (boundaries.point index 1 time)
    (Stereographic.metric_admitted (boundaries.point index 1 time))

/-- The original intrinsic connection consumes those same retained metric differential caches. -/
private def connection (index : Quadrant) (time : Rational) := Connection.ofDifferential (metricData index time)

/-- A supplied initial tangent vector constructs its actual original quotient transport curve and derivative cache. -/
example (index : Quadrant) (start time : Rational) (vector : Vector3 Rational) :
    let curve := Equator.transportCurve (boundaries.curve index 1) start vector
    let field := Differential.ofCurve curve
    let tangent := field.tangent time
    let velocity := (preparations.get index).differential.tangent time
    (connection index time).covariantDerivative ⟨velocity.re, velocity.im⟩
      (Equator.chartPoint curve time) ⟨tangent.re, tangent.im⟩ = ⟨0, 0⟩ := by
  exact Equator.transportCurve_parallel (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) _ start vector (boundaries.arc_curve index) rfl
    (preparations.get index).differential _ time (connection index time)

/-- The same actual constructed curve attains every supplied original initial tangent vector. -/
example (index : Quadrant) (start : Rational) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (boundaries.point index 1 start)) vector) :
    Stereographic.pushforward (boundaries.point index 1 start)
      (Equator.chartPoint (Equator.transportCurve (boundaries.curve index 1) start vector) start) = vector :=
  Equator.transportCurve_initial _ start vector
    (Equator.chartPoint_unit_of_curve (Sector.base index) (Quadrant.axis_radius index)
      (boundaries.curve index 1) (boundaries.arc_curve index) start) tangent

/-- The complete actual coordinate curve supplies its own original quotient derivative to the intrinsic connection. -/
example (index : Quadrant) (coefficients : Point Rational) (time : Rational) :
    let curve := Equator.chartCurve (boundaries.curve index 1) coefficients
    let field := Differential.ofCurve curve
    let tangent := field.tangent time
    let velocity := (preparations.get index).differential.tangent time
    (connection index time).covariantDerivative ⟨velocity.re, velocity.im⟩
      (Equator.chartPoint curve time) ⟨tangent.re, tangent.im⟩ = ⟨0, 0⟩ := by
  exact Equator.connection_parallel_curve (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) _ coefficients (boundaries.arc_curve index) rfl
    (preparations.get index).differential _ time (connection index time)

/-- The actual complete coordinate-curve derivative agrees with the same retained longitude/source caches. -/
example (index : Quadrant) (coefficients : Point Rational) (time : Rational) :
    let curve := Equator.chartCurve (boundaries.curve index 1) coefficients
    let field := Differential.ofCurve curve
    let tangent := field.tangent time
    Equator.chartDerivative (preparations.get index).differential
      (longitudeDifferentials.get index) coefficients time = ⟨tangent.re, tangent.im⟩ := by
  exact Equator.chartDerivative_curve (preparations.get index).differential
    (longitudeDifferentials.get index) _ coefficients (longitudeCurves_eq index) rfl time

/-- The original intrinsic connection annihilates the actual field derivative from the same supplied source caches. -/
example (index : Quadrant) (coefficients : Point Rational) (time : Rational) :
    (connection index time).covariantDerivative
      ⟨((preparations.get index).differential.tangent time).re,
        ((preparations.get index).differential.tangent time).im⟩
      (Equator.chartValue (boundaries.point index 1 time) coefficients)
      (Equator.chartDerivative (preparations.get index).differential
        (longitudeDifferentials.get index) coefficients time) = ⟨0, 0⟩ :=
  Equator.connection_parallel_on (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) (longitudeCurves.get index) (boundaries.arc_curve index)
    (longitudeCurves_eq index) (preparations.get index).differential
    (longitudeDifferentials.get index) coefficients time (connection index time)

/-- The same original intrinsic field coordinates realize the actual projected-parallel ambient frame. -/
example (index : Quadrant) (coefficients : Point Rational) (time : Rational) :
    Stereographic.pushforward (boundaries.point index 1 time)
      (Equator.chartValue (boundaries.point index 1 time) coefficients) =
      Equator.value (boundaries.point index 1 time) coefficients :=
  Equator.chartValue_pushforward _ coefficients
    (Equator.chartPoint_unit_of_curve (Sector.base index) (Quadrant.axis_radius index)
      (boundaries.curve index 1) (boundaries.arc_curve index) time)

/-- The equality view of each original source cache retains that entire supplied record. -/
example (index : Quadrant) :
    HEq ((preparations.get index).differential.cast (boundaries.arc_curve index))
      (sourceDifferentials.get index) :=
  ((preparations.get index).differential.cast_original (boundaries.arc_curve index)).trans
    (heq_of_eq (Sector.Boundaries.Preparations.ofDifferentials_differential sourceDifferentials index))

/-- Every actual original frame field is parallel along each same supplied stored quarter curve. -/
example (index : Quadrant) (coefficients : Point Rational) (time : Rational) :
    Tangent.project (Stereographic.position (boundaries.point index 1 time))
      (Equator.derivative (longitudeDifferentials.get index) latitudeDifferential coefficients time) =
      Vector3.zero :=
  Equator.parallel_on (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) (longitudeCurves.get index) latitudeCurve
    (boundaries.arc_curve index) (longitudeCurves_eq index) rfl
    (preparations.get index).differential (longitudeDifferentials.get index) latitudeDifferential coefficients time

/-- The genuine original sphere velocity consumes the same supplied quarter-curve derivative cache. -/
example (index : Quadrant) (time : Rational) :
    Tangent.Contains (Stereographic.position (boundaries.point index 1 time))
      (Equator.velocity (preparations.get index).differential time) :=
  Equator.velocity_tangent_on (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) (boundaries.arc_curve index) (preparations.get index).differential time

/-- The actual same original arc remains on its original filled primary curved-cell region. -/
example (index : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cells.Contains (Cells.primaryFace index) (boundaries.point index 1 time) := by
  change Sector.Contains (Cells.quadrant (Cells.primaryFace index)) (boundaries.point index 1 time)
  rewrite [Cells.quadrant_primary]
  exact boundaries.arc_contains index time lower upper

/-- The parallel fields use the original sphere metric and its actual retained derivative columns. -/
example (index : Quadrant) (time : Rational) (left right : Point Rational) :
    Vector3.dot (Stereographic.pushforward (boundaries.point index 1 time) left)
      (Stereographic.pushforward (boundaries.point index 1 time) right) =
      (Stereographic.metric.formAt (boundaries.point index 1 time)).pairing left right :=
  Stereographic.pushforward_pairing _ left right

/-- A non-axis tangent vector has its actual rational endpoint transport with both frame coefficients retained. -/
example : Equator.transport ⟨1, 0⟩ ⟨0, 1⟩ ⟨0, 3, 4⟩ = (⟨-3, 0, 4⟩ : Vector3 Rational) := by decide

/-- The original final quarter endpoint is the same retained first source point. -/
private theorem closed : boundaries.point 3 1 1 = boundaries.point 0 1 0 :=
  (boundaries.arc_endpoints 3).2.trans (boundaries.arc_endpoints 0).1.symm

/-- The actual projected parallel transport returns every original tangent vector to itself. -/
example (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (boundaries.point 0 1 0)) vector) :
    Equator.transport (boundaries.point 0 1 0) (boundaries.point 3 1 1) vector = vector := by
  rewrite [closed]
  exact Equator.transport_self _ vector
    (Equator.chartPoint_unit_of_curve (Sector.base 0) (Quadrant.axis_radius 0)
      (boundaries.curve 0 1) (boundaries.arc_curve 0) 0) tangent

/-- The same original source preparations materialize the actual frame-transition path tables once. -/
private def frameEdges := Transition.FramePath.Edges.ofPreparations preparations

/-- Those same stored tables supply their independent retained geometric comparisons. -/
private def frameComparisons := Transition.FramePath.Comparisons.ofEdges frameEdges

/-- The same actual closed geometry retains its signed frame charge despite its identity projected return. -/
example : frameComparisons.wholeTurn = Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) (-2) :=
  frameComparisons.wholeTurn_eq

/-- The original raw convention remains unchanged on that same supplied boundary and frame-path bank. -/
example : frameEdges.raw = -8 := frameComparisons.wholeRaw_eq

/-- Every original nonzero initial tangent vector excludes zero along its actual complete quarter field. -/
example (index : Quadrant) (start : Rational) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (boundaries.point index 1 start)) vector)
    (nonzero : vector ≠ Vector3.zero) :
    ∀ time, Equator.chartPoint (Equator.transportCurve (boundaries.curve index 1) start vector) time ≠ ⟨0, 0⟩ := by
  intro time
  exact Equator.transportCurve_nonzero (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) _ start vector (boundaries.arc_curve index) rfl tangent nonzero time

/-- An arbitrary supplied genuine field differential has the same turning coefficient as its old source cache. -/
example (index : Quadrant) (start time : Rational) (vector : Vector3 Rational)
    (tangent : Tangent.Contains (Stereographic.position (boundaries.point index 1 start)) vector)
    (nonzero : vector ≠ Vector3.zero) (fieldCurve : RationalCurve) (field : Differential fieldCurve)
    (original : fieldCurve = Equator.transportCurve (boundaries.curve index 1) start vector) :
    Turn.Differential.eta
      (⟨(fieldCurve.point time).re, (fieldCurve.point time).im⟩ : Pair Rational 1)
      ⟨(field.tangent time).re, (field.tangent time).im⟩ =
    Turn.Differential.eta
      (⟨((boundaries.curve index 1).point time).re, ((boundaries.curve index 1).point time).im⟩ : Pair Rational 1)
      ⟨((preparations.get index).differential.tangent time).re,
        ((preparations.get index).differential.tangent time).im⟩ :=
  Equator.transportCurve_turning (Sector.base index) (Quadrant.axis_radius index)
    (boundaries.curve index 1) fieldCurve start vector (boundaries.arc_curve index) original
    (preparations.get index).differential field tangent nonzero time

end TestPurelib.Geometry.SphereParallel
