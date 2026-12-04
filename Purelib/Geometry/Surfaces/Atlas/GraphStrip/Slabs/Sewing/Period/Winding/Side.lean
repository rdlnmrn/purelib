module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Frame
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame.Side

/-! # Period error of the calibrated direction on an original sewn edge -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings
  weightedAngularCoefficient)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {corner : Purelib.Topology.Surface.Triangulation.Corner layout.triangulation} {metric : Field}
  {partials : Field.Expressions metric}

/-- The exact coframe tag is paid from the original curve's determinant speed and native angular rate.

The coefficient being compared subtracts the same original first-axis
connection from the same intrinsic geodesic coefficient. Its rate bound
is uniform in the selected auxiliary period depth.
-/
public theorem calibratedFrame_error_le (jet : EdgeJet layout corner)
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((layout.edgeMap corner).eval ⟨time, 0⟩))
    (nonzero : jet.first.tangent time ≠ 0) (speedUpper angularUpper : Rational) :
    let point := (layout.edgeMap corner).eval ⟨time, 0⟩
    let density := calibratedDensity metric grid (grid.read 1)
    let velocity : Point Rational := ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩
    let speed := velocity.x * (metric.determinant.derivative 0).eval (environment point) +
      velocity.y * (metric.determinant.derivative 1).eval (environment point)
    let native := weightedAngularCoefficient jet.first jet.second connection (fun _ => 1) time
    let normalized := weightedAngularCoefficient jet.first jet.second connection
      (fun value => grid.density value / grid.read 1) time
    domain.Contains (metric.formAt point).determinant →
    Fraction.abs speed ≤ speedUpper → Fraction.abs native ≤ angularUpper →
    Fraction.abs (((jet.frame metric density).direction.turningCoefficient 1 time).re - normalized) ≤
      (1 / 2 : Rational) ^ grid.depth * PeriodFrame.sideComparisonBudget domain speedUpper angularUpper := by
  let point := (layout.edgeMap corner).eval ⟨time, 0⟩
  let frame := jet.frame metric (calibratedDensity metric grid (grid.read 1))
  let data := Field.Differential.ofPoint partials point admitted
  let coefficient := (frame.direction.turningCoefficient 1 time).re
  dsimp only
  intro covered speedBound angleBound
  have tangentDomain := jet.first.tangentCurve_defined time (jet.defined time lower upper)
  have density := (calibratedDensity_readings connection grid (grid.read 1) point admitted 0).1
  have read := frame.turningCoefficient_of_curve_domains rfl time tangentDomain
    (layout.edgeMap_defined corner time lower upper) admitted data density (jet.clockVelocity time lower upper)
  dsimp only at read
  rw [jet.tangentSource_point time, jet.tangentSource_tangent time] at read
  exact PeriodFrame.calibratedCurve_error_le jet.first jet.second connection grid domain domainPositive containsOne
    time point (jet.point_eq_map time lower upper) admitted nonzero speedUpper angularUpper coefficient
    read covered speedBound angleBound

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet
