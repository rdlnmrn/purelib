module

public import Purelib.Geometry.Space.Sphere.Tangent
public import Purelib.Geometry.Space.Sphere.Stereographic
public import Purelib.Geometry.Plane.Metric.Connection
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
public import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Point.Basic
import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring

/-!
# Original rational equatorial parallel frames

The original circle point is read in the original stereographic chart.
Its longitude field is the actual constant rotation of that same rational
curve, with supplied original quotient derivative caches. Latitude uses
the original constant segment. Their projected derivatives vanish at the
original ambient point, before any return-map or winding interpretation.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Equator

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- Read the actual original circle's two coordinates without replacing its rational-curve owner. -/
@[expose] def chartPoint (curve : RationalCurve) (time : Rational) : Point Rational :=
  let original := curve.point time
  ⟨original.re, original.im⟩

/-- The actual original unit-base circle lies on the original chart's unit-radius locus. -/
theorem chartPoint_unit (base : Canonical) (unit : base.normSq = 1) (time : Rational) :
    Stereographic.radiusSquared.eval (Point.environment (chartPoint (Circle.circle base) time)) = 1 := by
  rewrite [Stereographic.radiusSquared_eval]
  have original := Circle.normSq_circle_point base time
  rewrite [unit] at original
  exact original

/-- Adopt the original unit-circle equation for the same supplied actual quotient-curve owner. -/
theorem chartPoint_unit_of_curve (base : Canonical) (unit : base.normSq = 1)
    (curve : RationalCurve) (same : curve = Circle.circle base) (time : Rational) :
    Stereographic.radiusSquared.eval (Point.environment (chartPoint curve time)) = 1 :=
  (congrArg (fun original =>
    Stereographic.radiusSquared.eval (Point.environment (chartPoint original time))) same).trans
    (chartPoint_unit base unit time)

/-- The longitude field is the displayed counterclockwise unit direction at the same original equatorial point. -/
@[expose] def longitude (point : Point Rational) : Vector3 Rational := ⟨-point.y, point.x, 0⟩

/-- The latitude field uses the same fixed original third ambient axis. -/
@[expose] def latitude : Vector3 Rational := ⟨0, 0, 1⟩

/-- The original chart derivative reads the longitude field from its actual rotated source vector. -/
theorem longitude_pushforward (point : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    Stereographic.pushforward point ⟨-point.y, point.x⟩ = longitude point := by
  rewrite [Stereographic.pushforward_on_circle point _ unit]
  apply Vector3.ext <;> dsimp only [longitude] <;> ring1

/-- The same original chart derivative reads the latitude field from its actual radial source vector. -/
theorem latitude_pushforward (point : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    Stereographic.pushforward point point = latitude := by
  have radius : point.x * point.x + point.y * point.y = 1 :=
    (Stereographic.radiusSquared_eval point).symm.trans unit
  rewrite [Stereographic.pushforward_on_circle point point unit, radius]
  apply Vector3.ext <;> dsimp only [latitude] <;> ring1

/-- Longitude is tangent at the actual original sphere point on the equator. -/
theorem longitude_tangent (point : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    Tangent.Contains (Stereographic.position point) (longitude point) := by
  rewrite [Stereographic.position_on_circle point unit]
  dsimp only [Tangent.Contains, Vector3.dot, longitude]
  ring1

/-- Latitude is tangent at that same original equatorial sphere point. -/
theorem latitude_tangent (point : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    Tangent.Contains (Stereographic.position point) latitude := by
  rewrite [Stereographic.position_on_circle point unit]
  dsimp only [Tangent.Contains, Vector3.dot, latitude]
  ring1

/-- The original longitude field has unit ambient quadrance on the actual equator. -/
theorem longitude_unit (point : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    (longitude point).quadrance = 1 := by
  have radius := (Stereographic.radiusSquared_eval point).symm.trans unit
  change (-point.y) * (-point.y) + point.x * point.x + 0 * 0 = 1
  exact (show (-point.y) * (-point.y) + point.x * point.x + 0 * 0 =
    point.x * point.x + point.y * point.y by ring1).trans radius

/-- The actual fixed latitude axis has unit quadrance. -/
theorem latitude_unit : latitude.quadrance = 1 := by decide

/-- The two actual original equatorial frame fields are orthogonal. -/
theorem orthogonal (point : Point Rational) : Vector3.dot (longitude point) latitude = 0 := by
  dsimp only [Vector3.dot, longitude, latitude]
  ring1

/-- The longitude reading agrees with the actual rotated original quotient curve. -/
theorem longitude_curve (base : Canonical) (time : Rational) :
    longitude (chartPoint (Circle.circle base) time) =
      let original := ((Circle.circle base).scale Gaussian.Constants.imaginaryUnit).point time
      (⟨original.re, original.im, 0⟩ : Vector3 Rational) := by
  rewrite [scale_point]
  apply Vector3.ext <;>
    dsimp only [longitude, chartPoint, Gaussian.Constants.imaginaryUnit] <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The latitude reading agrees with the actual original constant segment at every parameter. -/
theorem latitude_curve (time : Rational) :
    latitude = (⟨0, 0, ((Line.segment 1 1).point time).re⟩ : Vector3 Rational) := by
  rewrite [Line.segment_point]
  apply Vector3.ext
  · rfl
  · rfl
  · change (1 : Rational) = 1 + time * (1 - 1)
    ring1

/-- Read the longitude derivative from the supplied actual rotated-curve derivative cache. -/
@[expose] def longitudeDerivative {curve : RationalCurve}
    (differential : Differential curve)
    (time : Rational) : Vector3 Rational :=
  let original := differential.tangent time
  ⟨original.re, original.im, 0⟩

/-- Read the latitude derivative from the supplied original constant-segment derivative cache. -/
@[expose] def latitudeDerivative {curve : RationalCurve} (differential : Differential curve) (time : Rational) :
    Vector3 Rational := ⟨0, 0, (differential.tangent time).re⟩

/-- Push the supplied original quotient-curve velocity through the same retained sphere-chart derivative columns. -/
@[expose] def velocity {curve : RationalCurve} (differential : Differential curve) (time : Rational) :
    Vector3 Rational :=
  let point := chartPoint curve time
  let original := differential.tangent time
  Stereographic.pushforward point ⟨original.re, original.im⟩

/-- The original circle velocity reads the horizontal derivative of the actual equatorial sphere curve. -/
theorem velocity_on_circle (base : Canonical) (unit : base.normSq = 1)
    (source : Differential (Circle.circle base)) (time : Rational) :
    velocity source time = ⟨(source.tangent time).re, (source.tangent time).im, 0⟩ := by
  have radial := Circle.tangent_orthogonal base source time
  unfold velocity
  rewrite [Stereographic.pushforward_on_circle _ _ (chartPoint_unit base unit time)]
  change (⟨(source.tangent time).re - ((Circle.circle base).point time).re *
      (((Circle.circle base).point time).re * (source.tangent time).re +
        ((Circle.circle base).point time).im * (source.tangent time).im),
    (source.tangent time).im - ((Circle.circle base).point time).im *
      (((Circle.circle base).point time).re * (source.tangent time).re +
        ((Circle.circle base).point time).im * (source.tangent time).im),
    ((Circle.circle base).point time).re * (source.tangent time).re +
      ((Circle.circle base).point time).im * (source.tangent time).im⟩ : Vector3 Rational) = _
  rewrite [radial]
  apply Vector3.ext <;> ring1

/-- The genuine original circle velocity is tangent at the same original ambient sphere point. -/
theorem velocity_tangent (base : Canonical) (unit : base.normSq = 1)
    (source : Differential (Circle.circle base)) (time : Rational) :
    Tangent.Contains (Stereographic.position (chartPoint (Circle.circle base) time)) (velocity source time) := by
  rewrite [velocity_on_circle base unit source time,
    Stereographic.position_on_circle _ (chartPoint_unit base unit time)]
  have radial := Circle.tangent_orthogonal base source time
  change ((Circle.circle base).point time).re * (source.tangent time).re +
    ((Circle.circle base).point time).im * (source.tangent time).im + 0 * 0 = 0
  exact (show ((Circle.circle base).point time).re * (source.tangent time).re +
      ((Circle.circle base).point time).im * (source.tangent time).im + 0 * 0 =
    ((Circle.circle base).point time).re * (source.tangent time).re +
      ((Circle.circle base).point time).im * (source.tangent time).im by ring1).trans radial

/-- The actual stored source curve and its complete supplied derivative cache give a tangent sphere velocity. -/
theorem velocity_tangent_on (base : Canonical) (unit : base.normSq = 1)
    (curve : RationalCurve) (same : curve = Circle.circle base) (source : Differential curve) (time : Rational) :
    Tangent.Contains (Stereographic.position (chartPoint curve time)) (velocity source time) := by
  have computed := velocity_tangent base unit (source.cast same) time
  have point := congrArg (fun original => chartPoint original time) same
  have position := congrArg Stereographic.position point
  have retained : velocity (source.cast same) time = velocity source time := by
    unfold velocity
    rewrite [source.cast_tangent same time, ← point]
    rfl
  rewrite [← position, retained] at computed
  exact computed

/-- The actual longitude derivative is radial at the same original unit sphere point.

The source and rotated-curve derivative caches remain supplied originals.
Their genuine constant-factor derivative law and original unit-radius
equation identify the normal multiple; no projected-return premise is used.
-/
theorem longitudeDerivative_normal (base : Canonical) (unit : base.normSq = 1)
    (source : Differential (Circle.circle base))
    (target : Differential ((Circle.circle base).scale Gaussian.Constants.imaginaryUnit)) (time : Rational) :
    longitudeDerivative target time =
      Vector3.scale
        (-(((Circle.circle base).point time).re * (source.tangent time).im -
          ((Circle.circle base).point time).im * (source.tangent time).re))
        (Stereographic.position (chartPoint (Circle.circle base) time)) := by
  have radius := (Stereographic.radiusSquared_eval (chartPoint (Circle.circle base) time)).symm.trans
    (chartPoint_unit base unit time)
  have radial := Circle.tangent_orthogonal base source time
  have derivative := source.tangent_scale Gaussian.Constants.imaginaryUnit target time
  rewrite [Stereographic.position_on_circle _ (chartPoint_unit base unit time)]
  unfold longitudeDerivative
  rewrite [derivative]
  let point := (Circle.circle base).point time
  let velocity := source.tangent time
  change point.re * point.re + point.im * point.im = 1 at radius
  change point.re * velocity.re + point.im * velocity.im = 0 at radial
  have first : -velocity.im =
      (-(point.re * velocity.im - point.im * velocity.re)) * point.re := by
    calc
      _ = -velocity.im * (point.re * point.re + point.im * point.im) := by rewrite [radius]; ring1
      _ = (-(point.re * velocity.im - point.im * velocity.re)) * point.re -
          point.im * (point.re * velocity.re + point.im * velocity.im) := by ring1
      _ = _ := by rewrite [radial]; ring1
  have second : velocity.re =
      (-(point.re * velocity.im - point.im * velocity.re)) * point.im := by
    calc
      _ = velocity.re * (point.re * point.re + point.im * point.im) := by rewrite [radius]; ring1
      _ = (-(point.re * velocity.im - point.im * velocity.re)) * point.im +
          point.re * (point.re * velocity.re + point.im * velocity.im) := by ring1
      _ = _ := by rewrite [radial]; ring1
  apply Vector3.ext
  · dsimp only [chartPoint, Gaussian.Constants.imaginaryUnit, Vector3.scale]
    simp only [Gaussian.Basic.mul_re]
    exact (show (0 : Rational) * velocity.re - 1 * velocity.im = -velocity.im by ring1).trans first
  · dsimp only [chartPoint, Gaussian.Constants.imaginaryUnit, Vector3.scale]
    simp only [Gaussian.Basic.mul_im]
    exact (show (0 : Rational) * velocity.im + 1 * velocity.re = velocity.re by ring1).trans second
  · dsimp only [chartPoint, Vector3.scale]
    ring1

/-- Longitude has zero actual projected derivative at every original unit-base circle point. -/
theorem longitude_parallel (base : Canonical) (unit : base.normSq = 1)
    (source : Differential (Circle.circle base))
    (target : Differential ((Circle.circle base).scale Gaussian.Constants.imaginaryUnit)) (time : Rational) :
    Tangent.project (Stereographic.position (chartPoint (Circle.circle base) time)) (longitudeDerivative target time) =
      Vector3.zero := by
  rewrite [longitudeDerivative_normal base unit source target time]
  exact Tangent.project_scale_normal _ (Stereographic.position_unit _) _

/-- The supplied original constant-segment cache gives the actual zero latitude derivative. -/
theorem latitudeDerivative_zero (differential : Differential (Line.segment 1 1)) (time : Rational) :
    latitudeDerivative differential time = Vector3.zero := by
  unfold latitudeDerivative
  rewrite [Line.segment_tangent]
  apply Vector3.ext
  · rfl
  · rfl
  · change ((1 : Canonical) - 1).re = 0
    decide

/-- Latitude has zero actual projected derivative at the same original sphere point. -/
theorem latitude_parallel (base : Canonical) (differential : Differential (Line.segment 1 1)) (time : Rational) :
    Tangent.project (Stereographic.position (chartPoint (Circle.circle base) time))
      (latitudeDerivative differential time) =
      Vector3.zero := by
  rewrite [latitudeDerivative_zero]
  apply Tangent.project_of_contains
  dsimp only [Tangent.Contains, Vector3.dot, Vector3.zero]
  ring1

/-- Read the ambient vector with the same supplied rational coefficients in the original equatorial frame. -/
@[expose] def value (point coefficients : Point Rational) : Vector3 Rational :=
  let first := longitude point
  Face.Chart.coordinates first latitude coefficients

/-- Read a supplied original ambient vector's two actual frame coefficients at the same equatorial point. -/
@[expose] def coordinates (point : Point Rational) (vector : Vector3 Rational) : Point Rational :=
  ⟨-point.y * vector.t + point.x * vector.r, vector.s⟩

/-- Actual equatorial frame coordinates recover the original supplied coefficient pair. -/
theorem coordinates_value (point coefficients : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    coordinates point (value point coefficients) = coefficients := by
  have radius := (Stereographic.radiusSquared_eval point).symm.trans unit
  apply Point.ext
  · change -point.y * (coefficients.x * (-point.y) + coefficients.y * 0) +
      point.x * (coefficients.x * point.x + coefficients.y * 0) = coefficients.x
    calc
      _ = coefficients.x * (point.x * point.x + point.y * point.y) := by ring1
      _ = coefficients.x := by rewrite [radius]; ring1
  · change coefficients.x * 0 + coefficients.y * 1 = coefficients.y
    ring1

/-- The actual frame reconstructs a supplied tangent vector at its original ambient sphere point. -/
theorem value_coordinates (point : Point Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1)
    (tangent : Tangent.Contains (Stereographic.position point) vector) :
    value point (coordinates point vector) = vector := by
  have radius := (Stereographic.radiusSquared_eval point).symm.trans unit
  rewrite [Stereographic.position_on_circle point unit] at tangent
  have radial : point.x * vector.t + point.y * vector.r = 0 := by
    change point.x * vector.t + point.y * vector.r + 0 * vector.s = 0 at tangent
    exact (show point.x * vector.t + point.y * vector.r =
      point.x * vector.t + point.y * vector.r + 0 * vector.s by ring1).trans tangent
  apply Vector3.ext
  · change (-point.y * vector.t + point.x * vector.r) * (-point.y) + vector.s * 0 = vector.t
    calc
      _ = vector.t * (point.x * point.x + point.y * point.y) -
          point.x * (point.x * vector.t + point.y * vector.r) := by ring1
      _ = vector.t := by rewrite [radius, radial]; ring1
  · change (-point.y * vector.t + point.x * vector.r) * point.x + vector.s * 0 = vector.r
    calc
      _ = vector.r * (point.x * point.x + point.y * point.y) -
          point.y * (point.x * vector.t + point.y * vector.r) := by ring1
      _ = vector.r := by rewrite [radius, radial]; ring1
  · change (-point.y * vector.t + point.x * vector.r) * 0 + vector.s * 1 = vector.s
    ring1

/-- Every actual frame combination is tangent at the same original equatorial sphere point. -/
theorem value_tangent (point coefficients : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    Tangent.Contains (Stereographic.position point) (value point coefficients) := by
  rewrite [Stereographic.position_on_circle point unit]
  dsimp only [Tangent.Contains, Vector3.dot, value, Face.Chart.coordinates, longitude, latitude,
    Vector3.add, Vector3.scale]
  ring1

/-- The original equatorial frame preserves the actual rational Euclidean pairing of its coefficient pairs. -/
theorem value_pairing (point left right : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    Vector3.dot (value point left) (value point right) = left.x * right.x + left.y * right.y := by
  have radius := (Stereographic.radiusSquared_eval point).symm.trans unit
  dsimp only [Vector3.dot, value, Face.Chart.coordinates, longitude, latitude, Vector3.add, Vector3.scale]
  calc
    _ = left.x * right.x * (point.x * point.x + point.y * point.y) + left.y * right.y := by ring1
    _ = _ := by rewrite [radius]; ring1

/-- Read the actual derivative of a constant-coefficient frame field from both supplied original derivative caches. -/
@[expose] def derivative {longitudeCurve latitudeCurve : RationalCurve}
    (longitudeData : Differential longitudeCurve)
    (latitudeData : Differential latitudeCurve) (coefficients : Point Rational) (time : Rational) :
    Vector3 Rational :=
  let first := longitudeDerivative longitudeData time
  let second := latitudeDerivative latitudeData time
  Face.Chart.coordinates first second coefficients

/-- The actual frame field reads original scaled and constant quotient curves in its three ambient coordinates. -/
theorem value_curve (base : Canonical) (coefficients : Point Rational) (time : Rational) :
    value (chartPoint (Circle.circle base) time) coefficients =
      let horizontal := (((Circle.circle base).scale Gaussian.Constants.imaginaryUnit).scale
        ⟨coefficients.x, 0⟩).point time
      let vertical := (Line.segment ⟨coefficients.y, 0⟩ ⟨coefficients.y, 0⟩).point time
      (⟨horizontal.re, horizontal.im, vertical.re⟩ : Vector3 Rational) := by
  rewrite [scale_point, scale_point, Line.segment_point]
  apply Vector3.ext
  · dsimp only [value, Face.Chart.coordinates, Vector3.add, Vector3.scale, longitude, latitude,
      chartPoint, Gaussian.Constants.imaginaryUnit]
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    ring1
  · dsimp only [value, Face.Chart.coordinates, Vector3.add, Vector3.scale, longitude, latitude,
      chartPoint, Gaussian.Constants.imaginaryUnit]
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    ring1
  · change coefficients.x * 0 + coefficients.y * 1 =
      coefficients.y + time * (coefficients.y - coefficients.y)
    ring1

/-- The frame derivative reads the genuine supplied derivative caches of those exact original coordinate curves.

The horizontal curve scales the same retained original longitude curve;
the vertical curve is its actual constant segment. Both quotient-rule
cache owners are supplied, and their formal derivative laws give the
three-coordinate reading without rebuilding either cache.
-/
theorem derivative_curve {base : Canonical}
    (longitudeData : Differential ((Circle.circle base).scale Gaussian.Constants.imaginaryUnit))
    (latitudeData : Differential (Line.segment 1 1)) (coefficients : Point Rational)
    (horizontal : Differential (((Circle.circle base).scale Gaussian.Constants.imaginaryUnit).scale
      ⟨coefficients.x, 0⟩))
    (vertical : Differential (Line.segment ⟨coefficients.y, 0⟩ ⟨coefficients.y, 0⟩)) (time : Rational) :
    derivative longitudeData latitudeData coefficients time =
      ⟨(horizontal.tangent time).re, (horizontal.tangent time).im, (vertical.tangent time).re⟩ := by
  have scaled := longitudeData.tangent_scale ⟨coefficients.x, 0⟩ horizontal time
  unfold derivative
  rewrite [latitudeDerivative_zero, scaled, Line.segment_tangent]
  apply Vector3.ext <;>
    dsimp only [Face.Chart.coordinates, Vector3.add, Vector3.scale, Vector3.zero, longitudeDerivative] <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re] <;> ring1

/-- Each constant-coefficient original frame field has zero actual tangential derivative along the original circle. -/
theorem parallel (base : Canonical) (unit : base.normSq = 1)
    (source : Differential (Circle.circle base))
    (longitudeData : Differential ((Circle.circle base).scale Gaussian.Constants.imaginaryUnit))
    (latitudeData : Differential (Line.segment 1 1)) (coefficients : Point Rational) (time : Rational) :
    Tangent.project (Stereographic.position (chartPoint (Circle.circle base) time))
      (derivative longitudeData latitudeData coefficients time) = Vector3.zero := by
  unfold derivative
  change Tangent.project _ (Vector3.add (Vector3.scale _ _) (Vector3.scale _ _)) = _
  rewrite [Tangent.project_linear, longitude_parallel base unit source longitudeData time,
    latitude_parallel base latitudeData time]
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale, Vector3.zero] <;> ring1

/-- The genuine original coordinate-curve derivatives have zero actual tangential projection along the same circle. -/
theorem parallel_curve (base : Canonical) (unit : base.normSq = 1)
    (source : Differential (Circle.circle base))
    (longitudeData : Differential ((Circle.circle base).scale Gaussian.Constants.imaginaryUnit))
    (latitudeData : Differential (Line.segment 1 1)) (coefficients : Point Rational)
    (horizontal : Differential (((Circle.circle base).scale Gaussian.Constants.imaginaryUnit).scale
      ⟨coefficients.x, 0⟩))
    (vertical : Differential (Line.segment ⟨coefficients.y, 0⟩ ⟨coefficients.y, 0⟩)) (time : Rational) :
    Tangent.project (Stereographic.position (chartPoint (Circle.circle base) time))
      ⟨(horizontal.tangent time).re, (horizontal.tangent time).im, (vertical.tangent time).re⟩ =
      Vector3.zero := by
  rewrite [← derivative_curve longitudeData latitudeData coefficients horizontal vertical time]
  exact parallel base unit source longitudeData latitudeData coefficients time

/-- Adopt the actual retained source and both field curves in the equatorial parallel-frame law.

The original curves and supplied derivative caches remain the executable
inputs. Equality views of their indices are used only in the proof;
pointwise tangent readbacks recover those exact original observations.
-/
theorem parallel_on (base : Canonical) (unit : base.normSq = 1)
    (sourceCurve longitudeCurve latitudeCurve : RationalCurve)
    (source_eq : sourceCurve = Circle.circle base)
    (longitude_eq : longitudeCurve = sourceCurve.scale Gaussian.Constants.imaginaryUnit)
    (latitude_eq : latitudeCurve = Line.segment 1 1)
    (source : Differential sourceCurve) (longitudeData : Differential longitudeCurve)
    (latitudeData : Differential latitudeCurve) (coefficients : Point Rational) (time : Rational) :
    Tangent.project (Stereographic.position (chartPoint sourceCurve time))
      (derivative longitudeData latitudeData coefficients time) = Vector3.zero := by
  have longitudeCurve_eq := longitude_eq.trans
    (congrArg (fun curve : RationalCurve => curve.scale Gaussian.Constants.imaginaryUnit) source_eq)
  have computed := parallel base unit (source.cast source_eq) (longitudeData.cast longitudeCurve_eq)
    (latitudeData.cast latitude_eq) coefficients time
  have point := congrArg (fun curve => Stereographic.position (chartPoint curve time)) source_eq
  have retained : derivative (longitudeData.cast longitudeCurve_eq) (latitudeData.cast latitude_eq) coefficients time =
      derivative longitudeData latitudeData coefficients time := by
    unfold derivative longitudeDerivative latitudeDerivative
    rewrite [longitudeData.cast_tangent longitudeCurve_eq time, latitudeData.cast_tangent latitude_eq time]
    rfl
  rewrite [← point, retained] at computed
  exact computed

/-- Transport a supplied original tangent vector by retaining its actual two equatorial frame coefficients. -/
@[expose] def transport (source target : Point Rational) (vector : Vector3 Rational) : Vector3 Rational :=
  let retained := coordinates source vector
  value target retained

/-- Equatorial transport has the required initial value on every supplied original tangent vector. -/
theorem transport_self (point : Point Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1)
    (tangent : Tangent.Contains (Stereographic.position point) vector) :
    transport point point vector = vector := value_coordinates point vector unit tangent

/-- The transported vector remains tangent at its same supplied original terminal sphere point. -/
theorem transport_tangent (source target : Point Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment target) = 1) :
    Tangent.Contains (Stereographic.position target) (transport source target vector) :=
  value_tangent target (coordinates source vector) unit

/-- Consecutive equatorial transports retain the original vector's same coefficient pair at the actual meeting point. -/
theorem transport_compose (source middle target : Point Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment middle) = 1) :
    transport middle target (transport source middle vector) = transport source target vector := by
  unfold transport
  rewrite [coordinates_value middle _ unit]
  rfl

/-- Reversing the same equatorial transport recovers the original supplied tangent vector. -/
theorem transport_reverse (source target : Point Rational) (vector : Vector3 Rational)
    (sourceUnit : Stereographic.radiusSquared.eval (Point.environment source) = 1)
    (targetUnit : Stereographic.radiusSquared.eval (Point.environment target) = 1)
    (tangent : Tangent.Contains (Stereographic.position source) vector) :
    transport target source (transport source target vector) = vector :=
  (transport_compose source target source vector targetUnit).trans (transport_self source vector sourceUnit tangent)

/-- Actual equatorial transport preserves the original ambient pairing of the two supplied tangent vectors. -/
theorem transport_pairing (source target : Point Rational) (left right : Vector3 Rational)
    (sourceUnit : Stereographic.radiusSquared.eval (Point.environment source) = 1)
    (targetUnit : Stereographic.radiusSquared.eval (Point.environment target) = 1)
    (leftTangent : Tangent.Contains (Stereographic.position source) left)
    (rightTangent : Tangent.Contains (Stereographic.position source) right) :
    Vector3.dot (transport source target left) (transport source target right) = Vector3.dot left right := by
  have target := value_pairing target (coordinates source left) (coordinates source right) targetUnit
  have original := value_pairing source (coordinates source left) (coordinates source right) sourceUnit
  rewrite [value_coordinates source left sourceUnit leftTangent,
    value_coordinates source right sourceUnit rightTangent] at original
  exact target.trans original.symm

/-- Read the actual original chart coordinates of the coefficient-combined equatorial frame. -/
@[expose] def chartValue (point coefficients : Point Rational) : Point Rational :=
  ⟨-coefficients.x * point.y + coefficients.y * point.x,
    coefficients.x * point.x + coefficients.y * point.y⟩

/-- The actual original chart derivative sends those coordinates to the same ambient frame value.

The original unit-radius equation identifies the coefficient pair's radial
reading. The same original tangent columns then recover both frame fields.
-/
theorem chartValue_pushforward (point coefficients : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1) :
    Stereographic.pushforward point (chartValue point coefficients) = value point coefficients := by
  have radius := (Stereographic.radiusSquared_eval point).symm.trans unit
  have radial : point.x * (chartValue point coefficients).x +
      point.y * (chartValue point coefficients).y = coefficients.y := by
    calc
      _ = coefficients.y * (point.x * point.x + point.y * point.y) := by dsimp only [chartValue]; ring1
      _ = _ := by rewrite [radius]; ring1
  rewrite [Stereographic.pushforward_on_circle point _ unit, radial]
  apply Vector3.ext <;>
    dsimp only [chartValue, value, Face.Chart.coordinates, longitude, latitude, Vector3.scale, Vector3.add] <;> ring1

/-- Construct the complete chart-coordinate field by scaling the same original rational curve. -/
@[expose] def chartCurve (curve : RationalCurve) (coefficients : Point Rational) : RationalCurve :=
  curve.scale ⟨coefficients.y, coefficients.x⟩

/-- The complete chart-coordinate curve retains the exact original denominator polynomial. -/
theorem chartCurve_denominator (curve : RationalCurve) (coefficients : Point Rational) :
    (chartCurve curve coefficients).denominator = curve.denominator := rfl

/-- The actual complete coordinate curve reads the same coefficient-combined field value. -/
theorem chartCurve_point (curve : RationalCurve) (coefficients : Point Rational) (time : Rational) :
    chartPoint (chartCurve curve coefficients) time = chartValue (chartPoint curve time) coefficients := by
  dsimp only [chartPoint, chartCurve, chartValue]
  rewrite [scale_point]
  apply Point.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The same actual complete coordinate curve realizes the original ambient parallel frame. -/
theorem chartCurve_pushforward (curve : RationalCurve) (coefficients : Point Rational) (time : Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment (chartPoint curve time)) = 1) :
    Stereographic.pushforward (chartPoint curve time) (chartPoint (chartCurve curve coefficients) time) =
      value (chartPoint curve time) coefficients := by
  rewrite [chartCurve_point]
  exact chartValue_pushforward _ coefficients unit

/-- The actual complete coordinate-curve derivative reads the genuine combined field derivative.

The supplied original source and field derivative caches obey the original
constant-factor quotient rule. Equality adoption preserves the actual field
curve and both original derivative tables; it occurs only in this proof.
-/
theorem chartCurve_derivative {sourceCurve fieldCurve : RationalCurve}
    (source : Differential sourceCurve) (field : Differential fieldCurve) (coefficients : Point Rational)
    (same : fieldCurve = chartCurve sourceCurve coefficients) (time : Rational) :
    (⟨(field.tangent time).re, (field.tangent time).im⟩ : Point Rational) =
      ⟨-coefficients.x * (source.tangent time).im + coefficients.y * (source.tangent time).re,
        coefficients.x * (source.tangent time).re + coefficients.y * (source.tangent time).im⟩ := by
  have scaled := source.tangent_scale ⟨coefficients.y, coefficients.x⟩ (field.cast same) time
  have actual := (field.cast_tangent same time).symm.trans scaled
  rewrite [actual]
  apply Point.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- A nonzero coefficient pair preserves every actual nonzero point of its supplied coordinate-field curve.

The field curve retains its original constant-scale construction equation.
The source point and coefficient pair exclude zero independently; no curve,
domain, preparation or scanner is constructed by this readback.
-/
theorem chartCurve_nonzero {sourceCurve fieldCurve : RationalCurve} (coefficients : Point Rational)
    (same : fieldCurve = chartCurve sourceCurve coefficients) (time : Rational)
    (coefficientNonzero : coefficients ≠ ⟨0, 0⟩) (sourceNonzero : chartPoint sourceCurve time ≠ ⟨0, 0⟩) :
    chartPoint fieldCurve time ≠ ⟨0, 0⟩ := by
  let factor : Pair Rational 1 := ⟨coefficients.y, coefficients.x⟩
  let position : Pair Rational 1 := ⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩
  have factorNonzero : factor ≠ 0 := by
    intro zero
    apply coefficientNonzero
    exact Point.ext (congrArg Pair.im zero) (congrArg Pair.re zero)
  have positionNonzero : position ≠ 0 := by
    intro zero
    exact sourceNonzero (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have product := Pair.mul_ne_zero_of_pos_parameter (by decide : (0 : Rational) < 1)
    factor position factorNonzero positionNonzero
  intro zero
  apply product
  have actual := (congrArg (fun curve => chartPoint curve time) same).trans
    (chartCurve_point sourceCurve coefficients time)
  have coordinates := actual.symm.trans zero
  apply Pair.ext
  · exact (show (factor * position).re = (chartValue (chartPoint sourceCurve time) coefficients).x by
      change coefficients.y * (sourceCurve.point time).re - 1 * coefficients.x * (sourceCurve.point time).im =
        -coefficients.x * (sourceCurve.point time).im + coefficients.y * (sourceCurve.point time).re
      ring1).trans (congrArg Point.x coordinates)
  · exact (show (factor * position).im = (chartValue (chartPoint sourceCurve time) coefficients).y by
      change coefficients.y * (sourceCurve.point time).im + coefficients.x * (sourceCurve.point time).re =
        coefficients.x * (sourceCurve.point time).re + coefficients.y * (sourceCurve.point time).im
      ring1).trans (congrArg Point.y coordinates)

/-- The same supplied coordinate-field derivative retains the source curve's actual turning coefficient.

Both formal derivative caches are retained. Their genuine constant-factor
readbacks identify the actual field position and tangent with one nonzero
quadratic factor; cancellation uses the original nonzero source point.
-/
theorem chartCurve_turning {sourceCurve fieldCurve : RationalCurve}
    (source : Differential sourceCurve) (field : Differential fieldCurve) (coefficients : Point Rational)
    (same : fieldCurve = chartCurve sourceCurve coefficients) (time : Rational)
    (coefficientNonzero : coefficients ≠ ⟨0, 0⟩) (sourceNonzero : chartPoint sourceCurve time ≠ ⟨0, 0⟩) :
    Turn.Differential.eta
      (⟨(fieldCurve.point time).re, (fieldCurve.point time).im⟩ : Pair Rational 1)
      ⟨(field.tangent time).re, (field.tangent time).im⟩ =
    Turn.Differential.eta
      (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Pair Rational 1)
      ⟨(source.tangent time).re, (source.tangent time).im⟩ := by
  let factor : Pair Rational 1 := ⟨coefficients.y, coefficients.x⟩
  let position : Pair Rational 1 := ⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩
  let tangent : Pair Rational 1 := ⟨(source.tangent time).re, (source.tangent time).im⟩
  have factorNonzero : factor ≠ 0 := by
    intro zero
    exact coefficientNonzero (Point.ext (congrArg Pair.im zero) (congrArg Pair.re zero))
  have positionNonzero : position ≠ 0 := by
    intro zero
    exact sourceNonzero (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have point : (⟨(fieldCurve.point time).re, (fieldCurve.point time).im⟩ : Pair Rational 1) =
      factor * position := by
    have actual := (congrArg (fun curve => chartPoint curve time) same).trans
      (chartCurve_point sourceCurve coefficients time)
    apply Pair.ext
    · exact (congrArg Point.x actual).trans (by
        change -coefficients.x * (sourceCurve.point time).im + coefficients.y * (sourceCurve.point time).re =
          coefficients.y * (sourceCurve.point time).re - 1 * coefficients.x * (sourceCurve.point time).im
        ring1)
    · exact (congrArg Point.y actual).trans (by
        change coefficients.x * (sourceCurve.point time).re + coefficients.y * (sourceCurve.point time).im =
          coefficients.y * (sourceCurve.point time).im + coefficients.x * (sourceCurve.point time).re
        ring1)
  have velocity : (⟨(field.tangent time).re, (field.tangent time).im⟩ : Pair Rational 1) =
      factor * tangent := by
    have actual := chartCurve_derivative source field coefficients same time
    apply Pair.ext
    · exact (congrArg Point.x actual).trans (by
        change -coefficients.x * (source.tangent time).im + coefficients.y * (source.tangent time).re =
          coefficients.y * (source.tangent time).re - 1 * coefficients.x * (source.tangent time).im
        ring1)
    · exact (congrArg Point.y actual).trans (by
        change coefficients.x * (source.tangent time).re + coefficients.y * (source.tangent time).im =
          coefficients.y * (source.tangent time).im + coefficients.x * (source.tangent time).re
        ring1)
  rewrite [point, velocity]
  exact Turn.Differential.multiply (by decide : (0 : Rational) < 1)
    factor position tangent factorNonzero positionNonzero

/-- Read the coordinate-field derivative from the same supplied original source and rotated-curve caches. -/
@[expose] def chartDerivative {sourceCurve longitudeCurve : RationalCurve}
    (source : Differential sourceCurve) (longitudeData : Differential longitudeCurve)
    (coefficients : Point Rational) (time : Rational) : Point Rational :=
  let sourceVelocity := source.tangent time
  let rotatedVelocity := longitudeData.tangent time
  ⟨coefficients.x * rotatedVelocity.re + coefficients.y * sourceVelocity.re,
    coefficients.x * rotatedVelocity.im + coefficients.y * sourceVelocity.im⟩

/-- The actual supplied rotated-curve derivative gives the genuine combined chart-field derivative.

The original constant-factor quotient rule consumes the two supplied caches.
Adoption of the rotated curve's defining equation occurs only in the proof.
-/
theorem chartDerivative_readback {sourceCurve longitudeCurve : RationalCurve}
    (source : Differential sourceCurve) (longitudeData : Differential longitudeCurve)
    (same : longitudeCurve = sourceCurve.scale Gaussian.Constants.imaginaryUnit)
    (coefficients : Point Rational) (time : Rational) :
    chartDerivative source longitudeData coefficients time =
      ⟨-coefficients.x * (source.tangent time).im + coefficients.y * (source.tangent time).re,
        coefficients.x * (source.tangent time).re + coefficients.y * (source.tangent time).im⟩ := by
  have rotated := source.tangent_scale Gaussian.Constants.imaginaryUnit (longitudeData.cast same) time
  have original := (longitudeData.cast_tangent same time).symm.trans rotated
  dsimp only [chartDerivative]
  rewrite [original]
  apply Point.ext <;>
    dsimp only [Gaussian.Constants.imaginaryUnit] <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The same supplied complete coordinate-curve cache agrees with the separately retained frame derivatives. -/
theorem chartDerivative_curve {sourceCurve longitudeCurve fieldCurve : RationalCurve}
    (source : Differential sourceCurve) (longitudeData : Differential longitudeCurve)
    (field : Differential fieldCurve) (coefficients : Point Rational)
    (sameLongitude : longitudeCurve = sourceCurve.scale Gaussian.Constants.imaginaryUnit)
    (sameField : fieldCurve = chartCurve sourceCurve coefficients) (time : Rational) :
    chartDerivative source longitudeData coefficients time =
      ⟨(field.tangent time).re, (field.tangent time).im⟩ :=
  (chartDerivative_readback source longitudeData sameLongitude coefficients time).trans
    (chartCurve_derivative source field coefficients sameField time).symm

/-- The original intrinsic connection annihilates the actual equatorial chart frame derivative.

The actual coefficient contraction leaves the unit-radius residual times a
linear velocity expression. The original unit-radius equation cancels it.
-/
theorem chartValue_parallel (point coefficients velocity : Point Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1)
    {admitted : Stereographic.metric.Admitted point}
    {data : Field.Differential Stereographic.metric point admitted} (connection : Connection data) :
    connection.covariantDerivative velocity (chartValue point coefficients)
      ⟨-coefficients.x * velocity.y + coefficients.y * velocity.x,
        coefficients.x * velocity.x + coefficients.y * velocity.y⟩ = ⟨0, 0⟩ := by
  have radius := (Stereographic.radiusSquared_eval point).symm.trans unit
  rewrite [Stereographic.covariantDerivative_on_circle point unit]
  apply Point.ext
  · calc
      _ = (point.x * point.x + point.y * point.y - 1) *
          (coefficients.x * velocity.y - coefficients.y * velocity.x) := by
        dsimp only [chartValue]
        ring1
      _ = 0 := by rewrite [radius]; ring1
  · calc
      _ = (point.x * point.x + point.y * point.y - 1) *
          (-coefficients.x * velocity.x - coefficients.y * velocity.y) := by
        dsimp only [chartValue]
        ring1
      _ = 0 := by rewrite [radius]; ring1

/-- Adopt the actual source curves and derivative caches in the same original intrinsic connection.

The supplied original metric differential and connection are indexed by the
actual retained source point. The rotated curve's defining equation is used
only to prove its genuine derivative readback; executable values continue to
consume the supplied source and rotated-curve caches.
-/
theorem connection_parallel_on (base : Canonical) (unit : base.normSq = 1)
    (sourceCurve longitudeCurve : RationalCurve) (sameSource : sourceCurve = Circle.circle base)
    (sameLongitude : longitudeCurve = sourceCurve.scale Gaussian.Constants.imaginaryUnit)
    (source : Differential sourceCurve) (longitudeData : Differential longitudeCurve)
    (coefficients : Point Rational) (time : Rational)
    {admitted : Stereographic.metric.Admitted (chartPoint sourceCurve time)}
    {data : Field.Differential Stereographic.metric (chartPoint sourceCurve time) admitted}
    (connection : Connection data) :
    connection.covariantDerivative ⟨(source.tangent time).re, (source.tangent time).im⟩
      (chartValue (chartPoint sourceCurve time) coefficients)
      (chartDerivative source longitudeData coefficients time) = ⟨0, 0⟩ := by
  rewrite [chartDerivative_readback source longitudeData sameLongitude coefficients time]
  exact chartValue_parallel (chartPoint sourceCurve time) coefficients _
    (chartPoint_unit_of_curve base unit sourceCurve sameSource time) connection

/-- The original intrinsic connection annihilates the actual complete coordinate curve's supplied derivative.

The source and field curves keep their original owners and derivative caches.
Their defining equations identify the actual field value and quotient-rule
derivative, then the same retained intrinsic connection supplies parallelism.
-/
theorem connection_parallel_curve (base : Canonical) (unit : base.normSq = 1)
    (sourceCurve fieldCurve : RationalCurve) (coefficients : Point Rational)
    (sameSource : sourceCurve = Circle.circle base) (sameField : fieldCurve = chartCurve sourceCurve coefficients)
    (source : Differential sourceCurve) (field : Differential fieldCurve) (time : Rational)
    {admitted : Stereographic.metric.Admitted (chartPoint sourceCurve time)}
    {data : Field.Differential Stereographic.metric (chartPoint sourceCurve time) admitted}
    (connection : Connection data) :
    connection.covariantDerivative ⟨(source.tangent time).re, (source.tangent time).im⟩
      (chartPoint fieldCurve time) ⟨(field.tangent time).re, (field.tangent time).im⟩ = ⟨0, 0⟩ := by
  have actual := congrArg (fun curve => chartPoint curve time) sameField
  rewrite [chartCurve_point] at actual
  rewrite [actual, chartCurve_derivative source field coefficients sameField time]
  exact chartValue_parallel (chartPoint sourceCurve time) coefficients _
    (chartPoint_unit_of_curve base unit sourceCurve sameSource time) connection

/-- Construct the actual coordinate curve transporting a supplied initial tangent vector.

The same original source curve and initial parameter determine the original
initial point. Its frame coefficients are computed once, then retained as
the constant scaling factor of that source curve's original numerator.
-/
@[expose] def transportCurve (curve : RationalCurve) (start : Rational) (vector : Vector3 Rational) : RationalCurve :=
  let source := chartPoint curve start
  let retained := coordinates source vector
  chartCurve curve retained

/-- The constructed transport curve retains the same original source denominator polynomial. -/
theorem transportCurve_denominator (curve : RationalCurve) (start : Rational) (vector : Vector3 Rational) :
    (transportCurve curve start vector).denominator = curve.denominator := rfl

/-- The actual transport curve's pushed-forward value is the original retained-coefficient transport. -/
theorem transportCurve_value (curve : RationalCurve) (start time : Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment (chartPoint curve time)) = 1) :
    Stereographic.pushforward (chartPoint curve time) (chartPoint (transportCurve curve start vector) time) =
      transport (chartPoint curve start) (chartPoint curve time) vector :=
  chartCurve_pushforward curve (coordinates (chartPoint curve start) vector) time unit

/-- The constructed actual transport curve attains the same original initial tangent vector. -/
theorem transportCurve_initial (curve : RationalCurve) (start : Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment (chartPoint curve start)) = 1)
    (tangent : Tangent.Contains (Stereographic.position (chartPoint curve start)) vector) :
    Stereographic.pushforward (chartPoint curve start) (chartPoint (transportCurve curve start vector) start) =
      vector :=
  (transportCurve_value curve start start vector unit).trans (transport_self _ vector unit tangent)

/-- The two actual constructed transport curves preserve the original initial tangent pairing. -/
theorem transportCurve_pairing (curve : RationalCurve) (start time : Rational) (left right : Vector3 Rational)
    (sourceUnit : Stereographic.radiusSquared.eval (Point.environment (chartPoint curve start)) = 1)
    (targetUnit : Stereographic.radiusSquared.eval (Point.environment (chartPoint curve time)) = 1)
    (leftTangent : Tangent.Contains (Stereographic.position (chartPoint curve start)) left)
    (rightTangent : Tangent.Contains (Stereographic.position (chartPoint curve start)) right) :
    Vector3.dot
      (Stereographic.pushforward (chartPoint curve time) (chartPoint (transportCurve curve start left) time))
      (Stereographic.pushforward (chartPoint curve time) (chartPoint (transportCurve curve start right) time)) =
      Vector3.dot left right := by
  rewrite [transportCurve_value curve start time left targetUnit,
    transportCurve_value curve start time right targetUnit]
  exact transport_pairing _ _ left right sourceUnit targetUnit leftTangent rightTangent

/-- Reanchoring the constructed curve at its actual transported value preserves the complete coordinate curve. -/
theorem transportCurve_rebase (curve : RationalCurve) (start middle : Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment (chartPoint curve middle)) = 1) :
    transportCurve curve middle (transport (chartPoint curve start) (chartPoint curve middle) vector) =
      transportCurve curve start vector := by
  dsimp only [transportCurve, transport]
  exact congrArg (chartCurve curve) (coordinates_value _ _ unit)

/-- The supplied original derivative of the constructed transport curve satisfies the original connection equation.

The actual source and transport curves retain their original nominal owners
and supplied quotient derivative caches. The defining transport equation is
used only in the proof to recover its retained initial frame coefficients.
-/
theorem transportCurve_parallel (base : Canonical) (unit : base.normSq = 1)
    (sourceCurve fieldCurve : RationalCurve) (start : Rational) (vector : Vector3 Rational)
    (sameSource : sourceCurve = Circle.circle base)
    (sameField : fieldCurve = transportCurve sourceCurve start vector)
    (source : Differential sourceCurve) (field : Differential fieldCurve) (time : Rational)
    {admitted : Stereographic.metric.Admitted (chartPoint sourceCurve time)}
    {data : Field.Differential Stereographic.metric (chartPoint sourceCurve time) admitted}
    (connection : Connection data) :
    connection.covariantDerivative ⟨(source.tangent time).re, (source.tangent time).im⟩
      (chartPoint fieldCurve time) ⟨(field.tangent time).re, (field.tangent time).im⟩ = ⟨0, 0⟩ :=
  connection_parallel_curve base unit sourceCurve fieldCurve (coordinates (chartPoint sourceCurve start) vector)
    sameSource sameField source field time connection

/-- The genuine equatorial source geometry excludes zero at every actual source parameter. -/
private theorem source_nonzero (base : Canonical) (unit : base.normSq = 1)
    (curve : RationalCurve) (same : curve = Circle.circle base) (time : Rational) :
    chartPoint curve time ≠ ⟨0, 0⟩ := by
  intro zero
  have radius := chartPoint_unit_of_curve base unit curve same time
  rewrite [zero, Stereographic.radiusSquared_eval] at radius
  change (0 : Rational) * 0 + 0 * 0 = 1 at radius
  have impossible : (0 : Rational) ≠ 1 := by decide
  exact impossible ((show (0 : Rational) = 0 * 0 + 0 * 0 by decide).trans radius)

/-- The actual original tangent-vector incidence excludes zero in its retained frame coefficients. -/
private theorem coefficients_nonzero (point : Point Rational) (vector : Vector3 Rational)
    (unit : Stereographic.radiusSquared.eval (Point.environment point) = 1)
    (tangent : Tangent.Contains (Stereographic.position point) vector) (nonzero : vector ≠ Vector3.zero) :
    coordinates point vector ≠ ⟨0, 0⟩ := by
  intro zero
  have original := value_coordinates point vector unit tangent
  have actual : value point (coordinates point vector) = Vector3.zero :=
    (congrArg (value point) zero).trans (Face.Chart.coordinates_origin (longitude point) latitude)
  exact nonzero (original.symm.trans actual)

/-- A nonzero original tangent vector gives a nowhere-zero actual equatorial transport curve.

The same supplied source curve retains its genuine unit-circle geometry.
Initial tangent incidence reconstructs the original vector and excludes
zero in its actual retained frame coefficients at every source parameter.
-/
theorem transportCurve_nonzero (base : Canonical) (unit : base.normSq = 1)
    (sourceCurve fieldCurve : RationalCurve) (start : Rational) (vector : Vector3 Rational)
    (sameSource : sourceCurve = Circle.circle base)
    (sameField : fieldCurve = transportCurve sourceCurve start vector)
    (tangent : Tangent.Contains (Stereographic.position (chartPoint sourceCurve start)) vector)
    (nonzero : vector ≠ Vector3.zero) (time : Rational) : chartPoint fieldCurve time ≠ ⟨0, 0⟩ := by
  exact chartCurve_nonzero (coordinates (chartPoint sourceCurve start) vector) sameField time
    (coefficients_nonzero _ vector (chartPoint_unit_of_curve base unit sourceCurve sameSource start)
      tangent nonzero) (source_nonzero base unit sourceCurve sameSource time)

/-- The actual original equatorial transport field has the source curve's same turning coefficient.

The original initial tangent vector and whole source geometry derive both
nonzero factors. The supplied genuine source and field differentials are
consumed directly; no derivative, preparation or scan factory is replayed.
-/
theorem transportCurve_turning (base : Canonical) (unit : base.normSq = 1)
    (sourceCurve fieldCurve : RationalCurve) (start : Rational) (vector : Vector3 Rational)
    (sameSource : sourceCurve = Circle.circle base)
    (sameField : fieldCurve = transportCurve sourceCurve start vector)
    (source : Differential sourceCurve) (field : Differential fieldCurve)
    (tangent : Tangent.Contains (Stereographic.position (chartPoint sourceCurve start)) vector)
    (nonzero : vector ≠ Vector3.zero) (time : Rational) :
    Turn.Differential.eta
      (⟨(fieldCurve.point time).re, (fieldCurve.point time).im⟩ : Pair Rational 1)
      ⟨(field.tangent time).re, (field.tangent time).im⟩ =
    Turn.Differential.eta
      (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Pair Rational 1)
      ⟨(source.tangent time).re, (source.tangent time).im⟩ :=
  chartCurve_turning source field (coordinates (chartPoint sourceCurve start) vector) sameField time
    (coefficients_nonzero _ vector (chartPoint_unit_of_curve base unit sourceCurve sameSource start)
      tangent nonzero) (source_nonzero base unit sourceCurve sameSource time)

end Purelib.Geometry.Space.Sphere.Equator
