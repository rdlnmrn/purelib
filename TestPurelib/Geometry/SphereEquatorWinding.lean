module

import Purelib.Geometry.Space.Sphere.Equator.Winding
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

/-!
# Same-source equatorial transport and filled curvature correction

The actual hemisphere bank supplies the latitude coordinate field, its
genuine derivative, independent winding and density source period. The
ambient return and the signed lifted correction are checked separately.
-/

namespace TestPurelib.Geometry.SphereEquatorWinding

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

/-- Retain one metric expression bank before the actual original equatorial points are admitted. -/
private def metricExpressions := Field.Expressions.ofMetric Stereographic.metric

/-- The original hemisphere point supplies the actual same metric differential and inverse cache. -/
private def data (index : Quadrant) (time : Rational) :=
  Field.Differential.ofPoint metricExpressions (Equator.chartPoint (Cells.Integral.boundaries.curve index 1) time)
    (Stereographic.metric_admitted _)

/-- The actual connection consumes that same original numeric metric cache. -/
private def connection (index : Quadrant) (time : Rational) := Connection.ofDifferential (data index time)

/-- The same original source quotient derivative is the latitude field's genuine parallel coordinate derivative. -/
example (index : Quadrant) (time : Rational) :
    let source := (Cells.Integral.preparations.get index).differential.tangent time
    (connection index time).covariantDerivative ⟨source.re, source.im⟩
      (Equator.chartPoint (Cells.Integral.boundaries.curve index 1) time) ⟨source.re, source.im⟩ = ⟨0, 0⟩ :=
  Equator.Winding.parallel index time (connection index time)

/-- The original coordinate path realizes the actual ambient latitude field through the original chart columns. -/
example (index : Quadrant) (time : Rational) :
    Stereographic.pushforward (Equator.chartPoint (Cells.Integral.boundaries.curve index 1) time)
      (Equator.chartPoint (Cells.Integral.boundaries.curve index 1) time) = Equator.latitude :=
  Equator.latitude_pushforward _
    (Equator.chartPoint_unit_of_curve (Sector.base index) (Quadrant.axis_radius index)
      (Cells.Integral.boundaries.curve index 1) (Cells.Integral.boundaries.arc_curve index) time)

/-- The separately constructed transport curve has the same actual coordinate readings on every retained arc. -/
example (index : Quadrant) (start time : Rational) :
    Equator.chartPoint
        (Equator.transportCurve (Cells.Integral.boundaries.curve index 1) start Equator.latitude) time =
      Equator.chartPoint (Cells.Integral.boundaries.curve index 1) time :=
  Equator.transportCurve_latitude_point _ start time

/-- The actual ambient transport returns latitude unchanged at the same retained final equatorial point. -/
example : Equator.transport (Cells.Integral.boundaries.point 0 1 0)
    (Cells.Integral.boundaries.point 3 1 1) Equator.latitude = Equator.latitude :=
  Equator.transport_latitude _ _

/-- The independently scanned coordinate-field lift still has one complete turn. -/
example : Equator.Winding.winding = 1 := Equator.Winding.winding_eq

/-- The original raw normalization remains four times that actual retained winding. -/
example : Equator.Winding.reductions.raw = 4 * Equator.Winding.winding := Equator.Winding.raw_eq_four_mul

/-- The retained signed return correction is computed from that original field scan. -/
example : Equator.Winding.correction.value = -1 := Equator.Winding.correction_value

/-- Reversal consumes the same actual original reduction and comparison caches. -/
example : Equator.Winding.reductions.reversedTurn = Equator.Winding.reductions.wholeTurn.inverse :=
  Equator.Winding.reductions.reversedTurn_eq_inverse

/-- Genuine original hemisphere density programs realize the same retained original period output. -/
example : Equivalence.NamedEquivalent Equator.Winding.hemisphereOutput.name Atlas.circleOutput.name :=
  Equator.Winding.curvature_period

/-- The actual curvature source cancels against the independently computed return correction's period multiple. -/
example : Equivalence.NamedEquivalent
    (CoherentNamed.add Equator.Winding.hemisphereOutput
      (intMultiple Equator.Winding.correction.value Atlas.circleOutput)).name
    (CoherentNamed.Coherence.exact 0).name := Equator.Winding.filled_balance

end TestPurelib.Geometry.SphereEquatorWinding
