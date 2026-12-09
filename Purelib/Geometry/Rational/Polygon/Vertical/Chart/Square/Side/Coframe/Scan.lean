module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Coframe
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Clearance
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Triangles.BarycentricSquare.Segment
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Constant
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Clearance -- shake: keep

/-! # Exact native and metric-coframe winding scans of the original half-side -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide.Jets

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Frame (ClockFloor)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}
variable {surface : triangles.Surface} {side : SquareSide triangles}

/-- A positive square floor for the original projective quotient denominator is one. -/
private def curveDenominatorFloor (jets : side.Jets surface) :
    ClockFloor (fun time => (jets.curve.denominatorAt time).normSq) :=
  ⟨1, by decide +kernel, fun time low high => by
    have normalized := (BarycentricSquare.map_denominator_bounds _ (side.nativePoint_mem time low high)).1
    change 1 ≤ (jets.curve.denominatorAt time).normSq
    rw [jets.curve_eq, SquareSide.curve, projectiveSegment_denominator]
    rw [← BarycentricSquare.normalizer_affine]
    change 1 ≤ (Cast.Path.ofCoordinate (BarycentricSquare.normalizer (side.nativePoint time))).normSq
    have squared := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) normalized 2
    refine ((show (1 : Rational) = 1 ^ 2 by decide +kernel).trans_le squared).trans_eq ?_
    dsimp only [Canonical.normSq, Cast.Path.ofCoordinate, BarycentricSquare.normalizer]
    ring1⟩

/-- The formal original tangent quotient retains its original positive squared denominator. -/
private def tangentDenominatorFloor (jets : side.Jets surface) :
    ClockFloor (fun time => (jets.first.tangentCurve.denominatorAt time).normSq) :=
  jets.curveDenominatorFloor.square.transfer fun time _ _ => by
    rw [jets.first.tangentCurve_denominatorAt, Canonical.normSq_mul, pow_two]

/-- The actual tangent quotient's squared norm retains the original geometric floor. -/
private def tangentNormFloor (jets : side.Jets surface) :
    ClockFloor (fun time => (jets.first.tangentCurve.point time).normSq) :=
  ⟨side.tangentFloor surface, side.tangentFloor_positive surface, fun time low high => by
    have source := jets.tangentFloor_le time low high
    refine source.trans_eq ?_
    rw [← jets.first.tangentCurve_point]
    dsimp only [Canonical.normSq, Crossing.Chain.point]
    ring1⟩

/-- The literal lifted chart uses its same original square lower bound at every clock tag. -/
private def positionFloors (surface : triangles.Surface) (side : SquareSide triangles)
    (axis : Fin 2) :
    ClockFloor (fun time => (environment (side.positionMap surface) axis).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2) :=
  ⟨1, by decide +kernel, fun time low high =>
    (show (1 : Rational) = 1 ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) (side.positionMap_denominator surface time low high axis) 2)⟩

/-- Scan the actual original tangent of the original directed half-side. -/
def nativeScan (jets : side.Jets surface) : Comparison jets.tangentSource.edge 1 :=
  let source := jets.tangentSource
  have proper : source.edge.start < source.edge.stop := by
    rw [source.edge_start, source.edge_stop]
    decide +kernel
  let allowed := Frame.clearance source proper jets.tangentDenominatorFloor jets.tangentNormFloor
  Comparison.scan source.edge (by decide +kernel) proper allowed

/-- Scan the actual coframe of this same original half-side using exact admitted metric and chart margins. -/
def calibratedScan (jets : side.Jets surface) {metric : Field}
    {admission : metric.Admission (surface.squareImage side.1)}
    (ceilings : admission.AngularCeilings) (grid : Quadrature)
    (image : Frame.Image metric (calibratedDensity metric grid (grid.read 1))
      (side.positionMap surface) jets.tangentSource)
    (interval : Interval.Bounds) (positive : 0 < interval.lower) (containsOne : interval.Contains 1)
    (covered : ∀ point, surface.squareImage side.1 point → interval.Contains (metric.formAt point).determinant) :
    Comparison image.direction.edge 1 :=
  image.scan ceilings grid interval positive containsOne covered
    (side.positionMap_defined surface) jets.position_mem (positionFloors surface side)
    jets.tangentDenominatorFloor jets.tangentNormFloor

/-- The original projective half-side has zero signed crossings because its actual direction is fixed. -/
theorem nativeCrossings_zero (jets : side.Jets surface)
    (native : Comparison jets.tangentSource.edge 1) : native.traversal.crossings = 0 := by
  let direction := side.direction surface
  let normal : Canonical := ⟨direction.x, direction.y⟩
  have nonzero : normal ≠ 0 := fun zero => side.direction_nonzero surface (congrArg Chain.point zero)
  have unit := comparison_unit jets.tangentSource native
  let factor (time : Rational) :=
    (jets.first.tangentCurve.denominatorAt time).normSq * side.clockFactor time
  refine native.crossings_of_scaled_constant normal nonzero unit factor ?_ ?_
  · intro time inside
    have low : 0 ≤ time := unit.1 ▸ inside.1
    have high : time ≤ 1 := unit.2 ▸ inside.2
    have source := jets.tangentDenominatorFloor
    have denom : 0 < (jets.first.tangentCurve.denominatorAt time).normSq :=
      source.property.1.trans_le (source.property.2 time low high)
    exact Arithmetic.mul_pos_direct denom (side.clockFactor_positive time low high)
  · intro time inside
    have low : 0 ≤ time := unit.1 ▸ inside.1
    have high : time ≤ 1 := unit.2 ▸ inside.2
    have nativePoint := jets.tangentSource.value_eq 1 time (jets.tangentDefined time low high)
    have actual := jets.tangent_direction time low high
    rw [nativePoint]
    apply Pair.ext
    · have velocity := congrArg Point.x actual
      change (jets.first.tangent time).re = side.clockFactor time * direction.x at velocity
      change (jets.first.tangentCurve.denominatorAt time).normSq *
        (jets.first.tangentCurve.point time).re = _
      rw [jets.first.tangentCurve_point, velocity]
      dsimp only [factor, normal, Pair.scale]
      ring1
    · have velocity := congrArg Point.y actual
      change (jets.first.tangent time).im = side.clockFactor time * direction.y at velocity
      change (jets.first.tangentCurve.denominatorAt time).normSq *
        (jets.first.tangentCurve.point time).im = _
      rw [jets.first.tangentCurve_point, velocity]
      dsimp only [factor, normal, Pair.scale]
      ring1

/-- The calibrated scan has the same zero signed crossings on the original projective half-side. -/
theorem calibratedCrossings_zero (jets : side.Jets surface) {metric : Field} {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials)
    (admission : metric.Admission (surface.squareImage side.1))
    (ceilings : admission.AngularCeilings) (grid : Quadrature)
    (interval : Interval.Bounds) (positive : 0 < interval.lower) (containsOne : interval.Contains 1)
    (covered : ∀ point, surface.squareImage side.1 point → interval.Contains (metric.formAt point).determinant)
    (framed : Comparison (jets.coframe metric grid).direction.edge 1) : framed.traversal.crossings = 0 := by
  let scale := PeriodFrame.calibratedScaleFloor interval
  let density := calibratedDensity metric grid (grid.read 1)
  have scalePositive := (PeriodFrame.calibratedScale_bounds grid interval positive containsOne containsOne).1
  let native := jets.nativeScan
  have paid := (jets.coframe metric grid).crossings_eq_of_domains native framed jets.tangentDefined
    (side.positionMap_defined surface) (jets.admitted admission) (fun time low high =>
      (calibratedDensity_readings connection grid (grid.read 1) ((side.positionMap surface).eval ⟨time, 0⟩)
        (jets.admitted admission time low high) 0).1)
    admission.firstLower scale (ceilings.row ^ 2) admission.first.property.1 scalePositive
    (Arithmetic.sq_nonneg_direct _) (fun time low high => by
      let point := (side.positionMap surface).eval ⟨time, 0⟩
      let inside := jets.position_mem time low high
      let admitted := jets.admitted admission time low high
      let data := Field.Differential.ofPoint partials point admitted
      have reading := calibratedDensity_readings connection grid (grid.read 1) point admitted 0
      have density_eq :
          density.eval (environment point) = grid.density (metric.formAt point).determinant / grid.read 1 :=
        reading.2.1.trans (by rw [Fraction.Field.div_eq_mul_inv_direct]; ring1)
      have last := (PeriodFrame.calibratedScale_bounds grid interval positive containsOne (covered point inside)).2.1
      have mixed := (ceilings.paid data inside).1.2
      rw [data.form_eq] at mixed
      have middle := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) mixed 2
      rw [Bounds.Abs.abs_sq_direct] at middle
      exact ⟨admission.first.property.2 point inside, last.trans_eq density_eq.symm, middle⟩)
  exact paid.trans (jets.nativeCrossings_zero native)

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide.Jets

end
