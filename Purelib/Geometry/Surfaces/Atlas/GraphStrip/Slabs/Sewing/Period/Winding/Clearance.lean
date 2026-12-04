module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Clearance
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Angular
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Frame
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # Cleared direction scans of an original sewn edge and its calibrated image -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition (Interval)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {corner : Corner layout.triangulation} {metric : Field} {depth : Nat}

open Boundary.Frame (ClockFloor)

/-- The actual tangent denominator is the square of the original common-coordinate denominator. -/
private def tangentDenominator (jet : EdgeJet layout corner)
    (checked : Prepared (strips (layout.source corner.face).1) (cuts (layout.source corner.face).1) depth) :
    ClockFloor (fun time => (jet.first.tangentCurve.denominatorAt time).normSq) := by
  let first := coordinateDenominatorFloor (corner := corner) checked 0
  let last := coordinateDenominatorFloor (corner := corner) checked 1
  let original : ClockFloor (fun time => (jet.curve.denominatorAt time).normSq) :=
    ⟨first.val * last.val, Arithmetic.mul_pos_direct first.property.1 last.property.1, fun time lo hi => by
      rw [jet.curve_eq]
      exact (layout.edgeLine corner).denominator_sq_lower time first.val last.val
        first.property.1.le last.property.1.le (first.property.2 time lo hi) (last.property.2 time lo hi)⟩
  exact original.square.transfer fun time _ _ => by
    rw [jet.first.tangentCurve_denominatorAt, Canonical.normSq_mul, pow_two]

/-- The actual squared velocity floor bounds the retained tangent quotient's original point norm. -/
private def tangentNorm (jet : EdgeJet layout corner) (jets : JetBounds jet) :
    ClockFloor (fun time => (jet.first.tangentCurve.point time).normSq) :=
  ⟨jets.floor, jets.positive, fun time lo hi => by
    change jets.floor ≤ (jet.first.tangentCurve.point time).normSq
    rw [jet.first.tangentCurve_point]
    exact ((jets.paid time lo hi).2.2).trans_eq (by dsimp only [Canonical.normSq]; ring1)⟩

/-- Scan the original native unit tangent without choosing a period grid.

The actual retained tangent curve supplies both its denominator-cleared
polynomial and its geometric norm floor.
-/
public def nativeScan (jet : EdgeJet layout corner) (jets : JetBounds jet)
    (checked : Prepared (strips (layout.source corner.face).1) (cuts (layout.source corner.face).1) depth) :
    Comparison jet.tangentSource.edge 1 := by
  let direction := jet.tangentSource
  have proper : direction.edge.start < direction.edge.stop := by
    rw [direction.edge_start, direction.edge_stop]
    decide +kernel
  let paid := Boundary.Frame.clearance direction proper (tangentDenominator jet checked) (tangentNorm jet jets)
  exact Comparison.scan direction.edge (by decide +kernel) proper paid

/-- Scan the actual supplied calibrated coframe image on the original unit clock.

The original quotient denominators and transformed tangent norm give
positive clearance for the same saved frame image. The independent native
scan can be retained across choices of the auxiliary period grid.
-/
@[noinline] public def calibratedScan (jet : EdgeJet layout corner) (jets : JetBounds jet)
    (checked : Prepared (strips (layout.source corner.face).1) (cuts (layout.source corner.face).1) depth)
    {admission : MetricAdmission (strips (layout.source corner.face).1) metric}
    (ceilings : admission.AngularCeilings) (grid : Quadrature)
    (image : Boundary.Frame.Image metric (calibratedDensity metric grid (grid.read 1))
      (layout.edgeMap corner) jet.tangentSource)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, (strips (layout.source corner.face).1).Contains point →
      domain.Contains (metric.formAt point).determinant) :
    Comparison image.direction.edge 1 :=
  image.scan ceilings grid domain domainPositive containsOne covered
    (fun time lower upper => layout.edgeMap_defined corner time lower upper)
    (fun time lower upper => by
      rw [layout.edgeMap_eval corner time lower upper]
      exact layout.edgePoint_mem corner time lower upper)
    (coordinateDenominatorFloor (corner := corner) checked)
    (tangentDenominator jet checked) (tangentNorm jet jets)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet
