module

import Purelib.Geometry.Space.Sphere
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Original
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Polynomial
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.PolynomialForm.Pullback
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback.Bounds
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial.Differential
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Pure original sphere curvature tests and its independently scanned period word

The original curve, differential and preparation banks are constructed once.
Four genuine quarter comparisons retain their independently computed scans;
the original eight faces select those same banks. The real triangle/cap
coefficient and boundary families supply the finite FTC soundness theorem.
Both physical charts, all signed Jacobians and the original octahedral Euler
count remain explicit, with no programme or completed-real integral owner.
-/

namespace TestPurelib.Geometry.SphereExact

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Original
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Original
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Space
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The same circle tangent bank pulls the actual canonical kernel back on its independently scanned interval. -/
example (index : Quadrant) :
    Turning.Pullback (preparations.get index) Circle.kernel 1 (comparisons.get index).interval :=
  boundaries.pullback index (preparations.get index) (comparisons.get index).interval

/-- The exact retained curvature chain derives one from the actual sphere metric at every coordinate point. -/
example (point : Point Rational) : (values point).curvature.gaussian = 1 := gaussian_one (values point).curvature

/-- Both distinct physical chart realizations induce that same retained metric at every face point. -/
example (face : Fin 8) (point : Point Rational) :
    Stereographic.metric.formAt point =
      Face.Chart.gram (Cells.tangent face point 0) (Cells.tangent face point 1) := Cells.metric_induced face point

/-- Primary and opposite faces retain their distinct original physical positions. -/
example (index : Quadrant) (point : Point Rational) :
    Cells.position (Cells.primaryFace index) point = Stereographic.position point ∧
      Cells.position (Cells.oppositeFace index) point = Opposite.position point :=
  ⟨Cells.position_primary index point, Cells.position_opposite index point⟩

/-- Actual original unit-sphere coverage selects a bounded inverse in its true retained triangle or cap map. -/
example (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) :
    let covered := Cells.Dissection.Cover.ofAmbient boundaries ambient unit
    Cells.position covered.2.face
      (Dissection.Parameters.mapPoint covered.2.2
        (triangleMaps.get (Cells.quadrant covered.2.face))
        (capMaps.get (Cells.quadrant covered.2.face))) = ambient := by
  let covered := Cells.Dissection.Cover.ofAmbient boundaries ambient unit
  exact covered.2.map_position (preparations.get (Cells.quadrant covered.2.face))
    (triangleOriginal _) (capOriginal _)

/-- Finite FTC/dissection compares actual eight-face curvature moments with the same original kernel tests. -/
example (stage : Nat) :
    (sumFin (fun face : Fin 8 => Sparse.rectangleIntegral Box.unit (triangleTarget stage face) +
        Sparse.rectangleIntegral Box.unit (capTarget stage)) -
      sumFin (fun _ : Fin 8 => (Integral.definiteIntegral (capBoundary stage).right ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
      8 * sumFin (fun _ : Fin 8 => 32 * (quarterRadius 64 stage +
        quarterRadius 64 stage) + 8 * quarterRadius 1 (2 * stage)) :=
  Cells.Dissection.Original.curvature_kernel_bound stage

/-- The same eight original face-selected quarter scans independently read two full turns. -/
example : Turn.Lifted.sum (by decide : (0 : Rational) < 1)
    (fun face : Fin 8 => (comparisons.get (Cells.quadrant face)).traversal.turn) [0, 1, 2, 3, 4, 5, 6, 7] =
      Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 :=
  Cells.Dissection.kernel_word_turn (fun face => preparations.get (Cells.quadrant face))
    (fun face => comparisons.get (Cells.quadrant face))

/-- The independent original Euler enumeration identifies that same scanned word without assigning a kernel integral. -/
example : Turn.Lifted.sum (by decide : (0 : Rational) < 1)
    (fun face : Fin 8 => (comparisons.get (Cells.quadrant face)).traversal.turn) [0, 1, 2, 3, 4, 5, 6, 7] =
      Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) Octahedron.owner.eulerCharacteristic :=
  Cells.Dissection.kernel_word_euler (fun face => preparations.get (Cells.quadrant face))
    (fun face => comparisons.get (Cells.quadrant face))

/-- Every retained period entry contains the same completed independent comparison and all its original caches. -/
example (index : Quadrant) : (reductions.get index).1 = comparisons.get index :=
  Boundaries.Reductions.ofComparisons_comparison comparisons index

/-- Consecutive period reductions keep their original actual endpoint samples, including the closing quarter. -/
example (index : Quadrant) : (reductions.get index).1.traversal.terminal.direction =
    (reductions.get (Quadrant.next index)).1.traversal.initial.direction := reductions.meeting index

/-- The actual curvature tests reduce to two copies of the same retained four-quarter period tests. -/
example (stage : Nat) :
    (sumFin (fun face : Fin 8 => Sparse.rectangleIntegral Box.unit (triangleTarget stage face) +
        Sparse.rectangleIntegral Box.unit (capTarget stage)) -
      2 * sumFin (fun _ : Quadrant => (Integral.definiteIntegral (capBoundary stage).right ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
      8 * sumFin (fun _ : Fin 8 => 32 * (quarterRadius 64 stage +
        quarterRadius 64 stage) + 8 * quarterRadius 1 (2 * stage)) :=
  Cells.Dissection.Original.curvature_period_bound stage

/-- The same four period reductions derive one full turn from their actual independent scans. -/
example : Turn.Lifted.sum (by decide : (0 : Rational) < 1)
    (fun index : Quadrant => (reductions.get index).turn) [0, 1, 2, 3] =
      Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 1 := reductions.full_turn

/-- Original eight-face incidence gives two ordered copies of that exact same retained period word. -/
example : Turn.Lifted.sum (by decide : (0 : Rational) < 1)
    (fun face : Fin 8 => (reductions.get (Cells.quadrant face)).turn) [0, 1, 2, 3, 4, 5, 6, 7] =
    Turn.Lifted.compose
      (Turn.Lifted.sum (by decide : (0 : Rational) < 1)
        (fun index : Quadrant => (reductions.get index).turn) [0, 1, 2, 3])
      (Turn.Lifted.sum (by decide : (0 : Rational) < 1)
        (fun index : Quadrant => (reductions.get index).turn) [0, 1, 2, 3]) :=
  Cells.Dissection.period_word_twice reductions

/-- Only after the literal two-copy occurrence map do the same independent period scans read two full turns. -/
example : Turn.Lifted.sum (by decide : (0 : Rational) < 1)
    (fun face : Fin 8 => (reductions.get (Cells.quadrant face)).turn) [0, 1, 2, 3, 4, 5, 6, 7] =
      Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 := by
  rewrite [Cells.Dissection.period_word_twice reductions, reductions.full_turn]
  exact Turn.Lifted.integerTurns_compose (by decide) 1 1

/-- The same eight original reduction occurrences read the independently enumerated Euler characteristic. -/
example : Turn.Lifted.sum (by decide : (0 : Rational) < 1)
    (fun face : Fin 8 => (reductions.get (Cells.quadrant face)).turn) [0, 1, 2, 3, 4, 5, 6, 7] =
      Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) Octahedron.owner.eulerCharacteristic := by
  rewrite [Cells.Dissection.period_word_twice reductions, reductions.full_turn, Octahedron.euler]
  exact Turn.Lifted.integerTurns_compose (by decide) 1 1

end TestPurelib.Geometry.SphereExact
