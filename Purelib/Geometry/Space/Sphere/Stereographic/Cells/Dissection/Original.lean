module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Turning
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Polynomial
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Geometry.Plane.PolynomialForm.Pullback
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback.Bounds
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial.Differential
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original sphere dissection tests

The retained original triangle and cap maps, derivative and curvature caches,
and stage-wise polynomial boundaries supply finite curvature-to-period bounds.
The period uses the independently prepared original circle reductions.
-/

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Original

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

/-- Retain the four actual radial triangle map owners. -/
@[expose] public def triangleMaps := Triangle.Radial.Map.ofQuadrants

/-- Every same stored triangle map has its exact original quadrant parent. -/
public theorem triangleOriginal (index : Quadrant) :
    triangleMaps.get index = Triangle.Radial.Map.ofQuadrant index := Triangle.Radial.Map.ofQuadrants_get index

/-- The cap map bank consumes those exact original prepared circle curves. -/
@[expose] public def capMaps := Cap.Map.ofPreparations preparations

/-- Every stored cap map retains the same actual prepared arc. -/
public theorem capOriginal (index : Quadrant) :
    capMaps.get index = Cap.Map.ofPrepared (preparations.get index) :=
  Cap.Map.ofPreparations_get preparations index

/-- Retain each actual triangle Jacobian and derivative-expression bank once. -/
@[expose] public def triangleExpressions :
    DependentVector (fun index : Quadrant => RationalMap.Expressions (triangleMaps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (triangleMaps.get index))

/-- Retain each actual cap Jacobian and derivative-expression bank once. -/
@[expose] public def capExpressions :
    DependentVector (fun index : Quadrant => RationalMap.Expressions (capMaps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (capMaps.get index))

/-- The original induced sphere metric supplies the common first/second expression bank. -/
@[expose] public def metricPartials := Field.Expressions.ofMetric Stereographic.metric

/-- Its genuine connection expressions consume those exact original metric partials. -/
@[expose] public def connectionExpressions := Connection.Expressions.ofPartials metricPartials

/-- Each actual point retains the complete original metric, connection and curvature chain. -/
@[expose] public def values (point : Point Rational) :=
  Curvature.Values.ofExpressions connectionExpressions point (metric_admitted point)

/-- The actual finite triangle coefficients share one original primitive factor outside their four entries. -/
@[expose] public def triangleCoefficients (stage : Nat) : VectorData (VectorData (Sparse Rational 2) 2) 4 :=
  let original := Primitive.Polynomial.coefficients (2 * stage)
  vectorOfFn (fun index => PolynomialForm.Pullback.coefficients (triangleExpressions.get index) original)

/-- Each stored triangle coefficient pair reads its exact supplied derivative-bank pullback. -/
public theorem triangleCoefficients_get (stage : Nat) (index : Quadrant) :
    (triangleCoefficients stage).get index = PolynomialForm.Pullback.coefficients
      (triangleExpressions.get index) (Primitive.Polynomial.coefficients (2 * stage)) :=
  by
    dsimp only [triangleCoefficients]
    exact vectorOfFn_apply _ index

/-- The quadrant-independent original cap coefficient pair is retained once at each finite stage. -/
@[expose] public def capCoefficients (stage : Nat) := Cap.Polynomial.coefficients (2 * stage)

/-- Retain the four actual boundary restrictions of every same triangle coefficient pair. -/
@[expose] public def triangleBoundary (coefficients : VectorData (VectorData (Sparse Rational 2) 2) 4) :
    DependentVector (fun index : Quadrant =>
      PolynomialBoundary Box.unit (coefficients.get index 0) (coefficients.get index 1)) :=
  DependentVector.ofFn (fun index => Primitive.Polynomial.boundary Box.unit (coefficients.get index))

/-- The same original cap restriction cache is shared where its coefficient pair is genuinely shared. -/
@[expose] public def capBoundary (stage : Nat) := Primitive.Polynomial.boundary Box.unit (capCoefficients stage)

/-- The true target polynomial is the exterior derivative of that same retained triangle coefficient pair. -/
@[expose] public def triangleTarget (stage : Nat) (face : Fin 8) :=
  PolynomialForm.exterior ((triangleCoefficients stage).get (Cells.quadrant face))

/-- The true cap target is the exterior derivative of its same retained coefficient pair. -/
@[expose] public def capTarget (stage : Nat) := PolynomialForm.exterior (capCoefficients stage)

/-- A supplied original triangle derivative bank pays its scalar model residual before concrete cache adoption. -/
private theorem triangleModel {map : RationalMap} {index : Quadrant}
    (same : map = Triangle.Radial.Map.ofQuadrant index) (expressions : RationalMap.Expressions map)
    (stage : Nat) (scale time : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
    (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    (density.eval (Point.environment (map.eval ⟨scale, time⟩)) *
        expressions.determinant.eval (Point.environment ⟨scale, time⟩) -
      (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
        (Primitive.Polynomial.coefficients (2 * stage)))).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤
          quarterRadius 64 stage := by
  cases same
  have disk := (Triangle.Radial.Map.contains index ⟨scale, time⟩
    scaleLower scaleUpper timeLower timeUpper).1.1
  have paid := Primitive.Polynomial.Pullback.density_error_quarter
    (Triangle.Radial.Map.unit_denominators index) expressions stage ⟨scale, time⟩ disk
  have determinant := Triangle.Radial.Map.determinant_eval index expressions (⟨scale, time⟩ : Point Rational)
  rewrite [determinant] at paid
  rewrite [determinant]
  have square := Arithmetic.pow_le_pow_direct scaleLower scaleUpper 2
  rewrite [one_pow] at square
  have nonnegative := quarterRadius_nonneg
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64)) stage
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct square nonnegative
  exact paid.trans (bounded.trans_eq (Fraction.Field.mul_one_direct _))

/-- The finite triangle target pays its true curvature-density-Jacobian residual, including the collapsed center. -/
private theorem triangleResidual (stage : Nat) (face : Fin 8) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    ((values ((triangleMaps.get (Cells.quadrant face)).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((triangleMaps.get (Cells.quadrant face)).eval ⟨scale, time⟩)) *
        (triangleExpressions.get (Cells.quadrant face)).determinant.eval (Point.environment ⟨scale, time⟩) -
      (triangleTarget stage face).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤
        quarterRadius 64 stage := by
  have paid := triangleModel (triangleOriginal (Cells.quadrant face))
    (triangleExpressions.get (Cells.quadrant face)) stage scale time scaleLower scaleUpper timeLower timeUpper
  rewrite [gaussian_one (values _).curvature, Fraction.Field.one_mul]
  dsimp only [triangleTarget]
  rewrite [triangleCoefficients_get]
  exact paid

/-- The actual finite cap target pays its own true curvature-density-Jacobian residual on the same closed square. -/
private theorem capResidual (stage : Nat) (face : Fin 8) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    ((values ((capMaps.get (Cells.quadrant face)).eval ⟨scale, time⟩)).curvature.gaussian *
        density.eval (Point.environment ((capMaps.get (Cells.quadrant face)).eval ⟨scale, time⟩)) *
        (capExpressions.get (Cells.quadrant face)).determinant.eval (Point.environment ⟨scale, time⟩) -
      (capTarget stage).eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤ quarterRadius 64 stage := by
  have paid := Cap.Polynomial.density_error_rate (preparations.get (Cells.quadrant face))
    (capOriginal _) (capExpressions.get (Cells.quadrant face)) stage ⟨scale, time⟩
    scaleLower scaleUpper timeLower timeUpper
  rewrite [Primitive.Polynomial.Pullback.error_quarter] at paid
  rewrite [gaussian_one (values _).curvature, Fraction.Field.one_mul]
  exact paid

/-- The actual cached outer polynomial pays its residual against the same original canonical circle kernel. -/
private theorem outerResidual (stage : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
      Evaluation.scalarEval time (capBoundary stage).right) ^ 2 ≤ quarterRadius 1 (2 * stage) := by
  have cache := congrArg Canonical.re ((capBoundary stage).right_eval time)
  change (GaussianEvaluation.eval (capBoundary stage).right
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at cache
  rewrite [GaussianEvaluation.eval_scalar] at cache
  change Evaluation.scalarEval time (capBoundary stage).right =
    (Cap.Polynomial.coefficients (2 * stage) 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) at cache
  rewrite [Cap.Polynomial.time_outer] at cache
  rewrite [cache]
  have actual := Cap.Boundary.angular_error_le (2 * stage) time lower upper
  exact (show ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
      (Sparse.Geometric.sum Cap.Polynomial.angularParameter (2 * stage)).eval
        (Point.environment (⟨1, time⟩ : Point Rational))) ^ 2 =
    ((Sparse.Geometric.sum Cap.Polynomial.angularParameter (2 * stage)).eval
        (Point.environment (⟨1, time⟩ : Point Rational)) -
      (Circle.kernel.eval (Cast.Path.ofCoordinate time)).re) ^ 2 by ring1).trans_le actual

/-- Finite FTC/dissection compares actual eight-face curvature moments with the same original kernel tests. -/
public theorem curvature_kernel_bound (stage : Nat) :
    (sumFin (fun face : Fin 8 => Sparse.rectangleIntegral Box.unit (triangleTarget stage face) +
        Sparse.rectangleIntegral Box.unit (capTarget stage)) -
      sumFin (fun _ : Fin 8 => (Integral.definiteIntegral (capBoundary stage).right ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
      8 * sumFin (fun _ : Fin 8 => 32 * (quarterRadius 64 stage +
        quarterRadius 64 stage) + 8 * quarterRadius 1 (2 * stage)) :=
  Cells.Dissection.curvature_kernel_bound values
    (fun face => triangleMaps.get (Cells.quadrant face)) (fun face => capMaps.get (Cells.quadrant face))
    (fun face => preparations.get (Cells.quadrant face)) (fun face => triangleOriginal (Cells.quadrant face))
    (fun face => capOriginal (Cells.quadrant face))
    (fun face => triangleExpressions.get (Cells.quadrant face)) (fun face => capExpressions.get (Cells.quadrant face))
    (fun depth face => (triangleCoefficients depth).get (Cells.quadrant face))
    (fun depth _ => capCoefficients depth) (fun depth face => triangleCoefficients_get depth (Cells.quadrant face))
    (fun _ _ => rfl) (fun depth face => (triangleBoundary (triangleCoefficients depth)).get (Cells.quadrant face))
    (fun depth _ => capBoundary depth) (triangleTarget stage) (fun _ => capTarget stage)
    (fun _ => (capBoundary stage).right) (fun _ => quarterRadius 64 stage)
    (fun _ => quarterRadius 64 stage) (fun _ => quarterRadius 1 (2 * stage))
    (triangleResidual stage) (capResidual stage) (fun _ => outerResidual stage)

/-- The same actual outer polynomial tests the genuine tangent form of its retained original quarter reduction. -/
private theorem etaResidual (stage : Nat) (index : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Turn.Differential.eta ((preparations.get index).position 1 time) ((preparations.get index).tangent 1 time) -
      Evaluation.scalarEval time (capBoundary stage).right) ^ 2 ≤ quarterRadius 1 (2 * stage) := by
  have endpoints := reductions.interval_eq index
  have inside : (reductions.get index).1.interval.Contains time :=
    ⟨endpoints.1.trans_le lower, upper.trans_eq endpoints.2.symm⟩
  exact ((reductions.get index).scalar_residual_eq (capBoundary stage).right time inside).symm.trans_le
    (outerResidual stage time lower upper)

/-- The actual curvature tests reduce to two copies of the same retained four-quarter period tests. -/
public theorem curvature_period_bound (stage : Nat) :
    (sumFin (fun face : Fin 8 => Sparse.rectangleIntegral Box.unit (triangleTarget stage face) +
        Sparse.rectangleIntegral Box.unit (capTarget stage)) -
      2 * sumFin (fun _ : Quadrant => (Integral.definiteIntegral (capBoundary stage).right ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
      8 * sumFin (fun _ : Fin 8 => 32 * (quarterRadius 64 stage +
        quarterRadius 64 stage) + 8 * quarterRadius 1 (2 * stage)) :=
  Cells.Dissection.curvature_period_bound values preparations reductions
    (fun face => triangleMaps.get (Cells.quadrant face)) (fun face => capMaps.get (Cells.quadrant face))
    (fun face => triangleOriginal (Cells.quadrant face)) (fun face => capOriginal (Cells.quadrant face))
    (fun face => triangleExpressions.get (Cells.quadrant face)) (fun face => capExpressions.get (Cells.quadrant face))
    (fun depth face => (triangleCoefficients depth).get (Cells.quadrant face))
    (fun depth _ => capCoefficients depth) (fun depth face => triangleCoefficients_get depth (Cells.quadrant face))
    (fun _ _ => rfl) (fun depth face => (triangleBoundary (triangleCoefficients depth)).get (Cells.quadrant face))
    (fun depth _ => capBoundary depth) (triangleTarget stage) (fun _ => capTarget stage)
    (fun _ => (capBoundary stage).right) (fun _ => quarterRadius 64 stage)
    (fun _ => quarterRadius 64 stage) (fun _ => quarterRadius 1 (2 * stage))
    (triangleResidual stage) (capResidual stage) (etaResidual stage)

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Original
