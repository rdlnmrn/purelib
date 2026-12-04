module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Clearance
import Purelib.Examples.Geometry.SquareRing.Metric
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Clearance
meta import Purelib.Examples.Geometry.SquareRing.Metric
meta import Purelib.Data.Rat.Fraction

namespace TestPurelib.Geometry.GraphStripSewnAngular

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity weightedAngularCoefficient)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Slabs (Sewing MetricAdmission)
open Slabs.Sewing
open Purelib.Examples.Geometry.SquareRing
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Partition (Interval)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The reciprocal ordinate retains its true positive affine denominator. -/
private def denominator : Sparse Rational 2 :=
  Sparse.add (Sparse.constant 1) (Sparse.mul (Sparse.constant (1 / 16)) (Sparse.atom 0))

/-- The closed strip under the reciprocal ordinate at the original rational window. -/
private def strip : GraphStrip :=
  ⟨⟨0, 1, by decide +kernel⟩, .constant 0, ⟨Sparse.constant 1, denominator⟩⟩

/-- The reciprocal strip is enclosed in its original unit square. -/
private def ambient : Box := ⟨0, 1, 0, 1, by decide +kernel, by decide +kernel⟩

/-- The literal denominator reads the original affine rational function. -/
private theorem denominator_read (point : Point Rational) : denominator.eval point.environment = 1 + point.x / 16 := by
  rw [denominator, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_constant,
    Sparse.eval_atom, Point.environment_zero]
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The graph source and its rational height certify the original enclosing box. -/
private theorem enclosed (point : Point Rational) (inside : strip.Contains point) :
    ambient.Contains ⟨point.x, point.y⟩ := by
  have denominatorLower : 1 ≤ denominator.eval (⟨point.x, 0⟩ : Point Rational).environment := by
    rw [denominator_read]
    exact (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Field.div_nonneg_direct inside.1.1 (by decide +kernel)))
  have denPositive := (show (0 : Rational) < 1 by decide +kernel).trans_le denominatorLower
  have upperBound : strip.upperAt point.x ≤ 1 := by
    change (Sparse.constant (1 : Rational)).eval (⟨point.x, 0⟩ : Point Rational).environment /
      denominator.eval (⟨point.x, 0⟩ : Point Rational).environment ≤ 1
    rw [Sparse.eval_constant]
    apply (Field.div_le_iff_pos denPositive).mpr
    rw [Fraction.Field.one_mul]
    exact denominatorLower
  have yLower := inside.2.1
  change (RationalFunction.constant (0 : Rational)).eval (⟨point.x, 0⟩ : Point Rational).environment ≤ point.y
    at yLower
  rw [RationalFunction.eval_constant] at yLower
  exact ⟨inside.1.1, inside.1.2, yLower, inside.2.2.trans upperBound⟩

/-- The varying physical metric is admitted on this same original reciprocal strip. -/
private def admission : MetricAdmission strip Metric.varying :=
  Metric.admitVarying strip fun _ inside => inside.1.1

/-- The determinant of the varying field lies in this original positive rational range. -/
private def determinantRange : Interval.Bounds := ⟨1, 5 / 4, by decide +kernel⟩

/-- The original chart's occupied abscissas bound its actual determinant. -/
private theorem determinantCovered (point : Point Rational) (inside : strip.Contains point) :
    determinantRange.Contains (Metric.varying.formAt point).determinant := by
  rw [Metric.varying_determinant]
  change (1 : Rational) ≤ 1 + 1 / 4 * point.x ∧ 1 + 1 / 4 * point.x ≤ 5 / 4
  have nonnegative := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 1 / 4 by decide +kernel) inside.1.1
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1.2
    (show (0 : Rational) ≤ 1 / 4 by decide +kernel)
  exact ⟨(show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative),
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) upper).trans_eq (by decide +kernel)⟩

/-- Retain the original cut bank and its chart rather than flattening the edges into straight segments. -/
private def checkReady (checked : Slabs.Prepared strip [1 / 2] 3) : Bool :=
  let bank := checked.slabs
  let layout : Sewing (fun _ : Fin 1 => strip) (fun _ => [1 / 2]) bank.vertex :=
    Sewing.ofBanks (fun _ => bank) (fun _ => checked.regular) (fun _ point => point)
      (fun _ _ => rfl) (fun _ _ _ same => same)
  let partials := Field.Expressions.ofMetric Metric.varying
  let connection := Connection.Expressions.ofPartials partials
  let ceilings := admission.angularCeilings ambient enclosed
  let vertices := Corner.faceBlocks layout.triangulation
  let bounded := vertices.all fun corner =>
    let jet := layout.edgeJet corner
    let jets := jet.jetBounds checked
    let bounds := jet.angularBoundsOfJets jets ceilings
    let native := jet.nativeScan jets checked
    let grid := Quadrature.build 1
    let image := jet.frame Metric.varying (calibratedDensity Metric.varying grid (grid.read 1))
    let framed := jet.calibratedScan jets checked ceilings grid image determinantRange
      (by decide +kernel) (by decide +kernel) determinantCovered
    decide (native.traversal.crossings = framed.traversal.crossings) &&
      ([0, 1 / 2, 1] : List Rational).all fun time =>
        decide (jet.first.tangent time ≠ 0 ∧
          Fraction.abs (jet.determinantSpeed Metric.varying time) ≤ bounds.speed ∧
          Fraction.abs (weightedAngularCoefficient jet.first jet.second connection (fun _ => 1) time) ≤ bounds.angular)
  let bent := vertices.any fun corner =>
    decide ((layout.edgeJet corner).second.tangent (1 / 2) ≠ 0)
  (vertices.length == 12) && bounded && bent

/-- Prepare the same explicitly cut rational strip at its fixed ordinary depth. -/
private def check : Bool :=
  match Slabs.prepare strip [1 / 2] 3 with
  | .ready checked => checkReady checked
  | _ => false

#guard check

end TestPurelib.Geometry.GraphStripSewnAngular
