module

import Purelib.Tactic.Ring

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.Geometry.Plane.RationalForm

import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Curvature.Values

import Purelib.Geometry.Plane.PolynomialForm
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Integration.CertifiedProgram
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Evaluation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Genuine density meaning of supplied triangle and cap source caches

Both actual region maps, derivative banks, initial boundary caches and
programs are retained before their interpretation certificates. The same
prepared program caches pay density residuals at every original region
point through the actual inverse coordinates. Polynomial-test and alternate
family comparisons consume the genuine residual proofs independently of
period, winding or Euler data.
-/

namespace TestPurelib.Geometry.SphereIntegral

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

/-- The original first-quadrant triangle map is retained before its derivative bank. -/
private def triangleMap := Triangle.Radial.Map.ofQuadrant 0

/-- The original first/second/Jacobian caches belong to that same triangle map. -/
private def triangleExpressions := RationalMap.Expressions.ofMap triangleMap

/-- The actual original zero-stage triangle boundary is retained before its source family. -/
private def triangleInitial := Triangle.Integral.boundary triangleExpressions 0

/-- The triangle family adopts that same original zero cache. -/
private def triangleFamily : Triangle.Integral.ModelFamily triangleExpressions :=
  fun
    | 0 => triangleInitial
    | depth + 1 => Triangle.Integral.boundary triangleExpressions (depth + 1)

/-- The actual triangle program consumes the same supplied original boundary family. -/
private def triangleProgram := Triangle.Integral.programOfFamily rfl triangleExpressions triangleFamily

/-- The density interpretation adopts the original program without rebuilding it. -/
private theorem triangleInterpretation : PolynomialBoundary.Family.Integrates triangleFamily
    (fun point => density.eval (Point.environment (triangleMap.eval ⟨point.re, point.im⟩)) *
      triangleExpressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 triangleProgram :=
  Triangle.Integral.integrates rfl triangleExpressions triangleFamily triangleProgram rfl

/-- The original finite curved boundary bank is retained before its supplied differential/preparation banks. -/
private def boundaries := Boundaries.ofQuadrants

/-- The supplied original circle quotient derivatives are stored before their preparations. -/
private def differentials := Boundaries.Differentials.ofCurves boundaries

/-- The preparation bank adopts those same original derivative caches. -/
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- The original chord-cap map consumes its same stored preparation. -/
private def capMap := Cap.Map.ofPrepared (preparations.get 0)

/-- The actual partial/Jacobian bank is retained for that same original cap map. -/
private def capExpressions := RationalMap.Expressions.ofMap capMap

/-- The original cap zero-stage source cache is retained before the supplied family. -/
private def capInitial := Cap.Integral.boundary 0

/-- The actual cap family adopts its same original zero-stage cache. -/
private def capFamily : Cap.Integral.ModelFamily :=
  fun
    | 0 => capInitial
    | depth + 1 => Cap.Integral.boundary (depth + 1)

/-- The original cap source program consumes that same supplied family and map banks. -/
private def capProgram := Cap.Integral.programOfFamily (preparations.get 0) rfl capExpressions capFamily

/-- The same original cap program has genuine integrand-indexed meaning without a boundary-period value. -/
private theorem capInterpretation : PolynomialBoundary.Family.Integrates capFamily
    (fun point => density.eval (Point.environment (capMap.eval ⟨point.re, point.im⟩)) *
      capExpressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 capProgram :=
  Cap.Integral.integrates (preparations.get 0) rfl capExpressions capFamily capProgram rfl

/-- One original triangle request selects and retains its exact original program cache once. -/
private def triangleRequested (request : CertifiedProgram.Request) := triangleProgram.prepare request

/-- One original cap request selects and retains its exact original program cache once. -/
private def capRequested (request : CertifiedProgram.Request) := capProgram.prepare request

/-- The retained selected triangle cache has its actual differentiated interior moment at the same original index. -/
example (request : CertifiedProgram.Request) : (triangleRequested request).cache.sample =
    (⟨Triangle.Integral.moment triangleExpressions (triangleRequested request).index, 0⟩ : Canonical) :=
  triangleInterpretation.prepared_sample_moment (triangleRequested request)

/-- The retained selected cap cache reads its actual differentiated interior moment at that same selected index. -/
example (request : CertifiedProgram.Request) : (capRequested request).cache.sample =
    (⟨Cap.Integral.moment (capRequested request).index, 0⟩ : Canonical) :=
  capInterpretation.prepared_sample_moment (capRequested request)

/-- Each actual supplied triangle sample is its same genuinely differentiated polynomial interior moment. -/
example (depth : Nat) : triangleProgram.approximation.sample depth =
    (⟨Triangle.Integral.moment triangleExpressions depth, 0⟩ : Canonical) :=
  triangleInterpretation.sample_moment depth

/-- Each actual cap sample is the original differentiated interior moment of the unchanged rational map model. -/
example (depth : Nat) : capProgram.approximation.sample depth = (⟨Cap.Integral.moment depth, 0⟩ : Canonical) :=
  capInterpretation.sample_moment depth

/-- The selected triangle cache pays density error through the actual inverse on every original region point. -/
example (request : CertifiedProgram.Request) (prepared : CertifiedProgram.Program.Prepared triangleProgram request)
    (original : Point Rational) (inside : Triangle.Contains 0 original) :
    (density.eval (Point.environment original) *
        triangleExpressions.determinant.eval (Point.environment (Triangle.Radial.coordinates 0 original)) -
      (PolynomialForm.exterior (Triangle.Integral.coefficients triangleExpressions prepared.index)).eval
        (Point.environment (Triangle.Radial.coordinates 0 original))) ^ 2 < request.target :=
  Triangle.Integral.prepared_region_residual rfl triangleExpressions triangleFamily triangleProgram rfl
    prepared original inside

/-- The actual selected cap cache pays density error through its genuine rational inverse on the whole original cap. -/
example (request : CertifiedProgram.Request) (prepared : CertifiedProgram.Program.Prepared capProgram request)
    (original : Point Rational) (inside : Cap.Contains 0 original) :
    (density.eval (Point.environment original) *
        capExpressions.determinant.eval (Point.environment (Cap.coordinates 0 original)) -
      (PolynomialForm.exterior (Cap.Polynomial.coefficients (2 * prepared.index))).eval
        (Point.environment (Cap.coordinates 0 original))) ^ 2 < request.target :=
  Cap.Integral.prepared_region_residual (preparations.get 0) rfl capExpressions capFamily capProgram rfl
    prepared original inside

/-- An arbitrary polynomial's genuine whole-box density residual pays its moment against the same retained cap program.

The polynomial is an independent supplied original table. Its estimate is
pointwise against the unchanged cap-map density and original Jacobian, so
the conclusion compares the actual moment and program sample.
-/
example (depth : Nat) (polynomial : Sparse Rational 2) (bound : Rational)
    (residual : ∀ point : Canonical, Box.unit.Contains point →
      (density.eval (Point.environment (capMap.eval ⟨point.re, point.im⟩)) *
          capExpressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) -
        polynomial.eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤ bound) :
    Norm.Basic.normSq (capProgram.approximation.sample depth -
      (⟨Sparse.rectangleIntegral Box.unit polynomial, 0⟩ : Canonical)) ≤
        8 * (quarterRadius 64 depth + bound) * ((1 - 0 : Rational) * (1 - 0)) ^ 2 :=
  capInterpretation.polynomial_error_le depth polynomial bound residual

/-- An independent supplied triangle family/program agrees through its same genuine integrand residuals. -/
example (family : Triangle.Integral.ModelFamily triangleExpressions) (program : CachedProgram)
    (same : program = Triangle.Integral.programOfFamily rfl triangleExpressions family) (depth : Nat) :
    Norm.Basic.normSq (triangleProgram.approximation.sample depth - program.approximation.sample depth) ≤
      quarterRadius (8 * (64 + 64) * ((1 - 0 : Rational) * (1 - 0)) ^ 2) depth :=
  triangleInterpretation.sample_difference_le
    (Triangle.Integral.integrates rfl triangleExpressions family program same) depth

/-- Retain the original sphere metric partial bank before its common connection/curvature expression caches. -/
private def metricPartials := Field.Expressions.ofMetric metric

/-- Both independent original area programs use the same retained sphere connection-expression owner. -/
private def connectionExpressions := Connection.Expressions.ofPartials metricPartials

/-- Retain the actual curvature expressions of that same connection bank before interpreting either area program. -/
private def curvatureExpressions := Curvature.Expressions.ofConnection connectionExpressions

/-- The original sphere determinant certificate supplies the actual shared scaled curvature/connection bank. -/
private def scaled := Connection.Scaled.ofCurvature curvatureExpressions densityFactor.factorization

/-- Complete the genuinely missing numeric chain at an actual image from the same retained expression banks. -/
private def values (point : Point Rational) := Curvature.Values.ofExpressions connectionExpressions point
  (metric_admitted point)

/-- The independent triangle program retains its curvature meaning with its original source and request caches. -/
private theorem triangleCurvature : PolynomialBoundary.Family.Integrates triangleFamily
    (fun point => scaled.curvatureCoefficient.eval (Point.environment (triangleMap.eval ⟨point.re, point.im⟩)) *
      triangleExpressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 triangleProgram :=
  Triangle.Integral.curvature_integrates scaled values rfl triangleExpressions triangleFamily triangleProgram rfl

/-- The independent cap program adopts its curved-map curvature meaning with its original models and caches. -/
private theorem capCurvature : PolynomialBoundary.Family.Integrates capFamily
    (fun point => scaled.curvatureCoefficient.eval (Point.environment (capMap.eval ⟨point.re, point.im⟩)) *
      capExpressions.determinant.eval (Point.environment ⟨point.re, point.im⟩)) 64 capProgram :=
  Cap.Integral.curvature_integrates scaled values (preparations.get 0) rfl capExpressions capFamily capProgram rfl

/-- Every actual original triangle request pays the genuine curvature residual at that same saved selected stage. -/
example (request : CertifiedProgram.Request) (point : Canonical) (inside : Box.unit.Contains point) :
    (scaled.curvatureCoefficient.eval (Point.environment (triangleMap.eval ⟨point.re, point.im⟩)) *
        triangleExpressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) -
      (PolynomialForm.exterior
        (Triangle.Integral.coefficients triangleExpressions (triangleRequested request).index)).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 < request.target :=
  triangleCurvature.prepared_residual (triangleRequested request) point inside

/-- Every retained cap request pays its curvature residual at the same original source cache and stage. -/
example (request : CertifiedProgram.Request) (point : Canonical) (inside : Box.unit.Contains point) :
    (scaled.curvatureCoefficient.eval (Point.environment (capMap.eval ⟨point.re, point.im⟩)) *
        capExpressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) -
      (PolynomialForm.exterior (Cap.Polynomial.coefficients (2 * (capRequested request).index))).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 < request.target :=
  capCurvature.prepared_residual (capRequested request) point inside

/-- Each original assembled triangle occurrence retains its actual curvature meaning on its own public source bank. -/
example (index : Quadrant) : PolynomialBoundary.Family.Integrates (Cells.Integral.triangleFamilies.get index)
    (fun point => scaled.curvatureCoefficient.eval
      (Point.environment ((Cells.Integral.triangleMaps.get index).eval ⟨point.re, point.im⟩)) *
        (Cells.Integral.triangleExpressions.get index).determinant.eval
          (Point.environment ⟨point.re, point.im⟩)) 64 (Cells.Integral.trianglePrograms.get index) :=
  Cells.Integral.triangle_curvature_integrates scaled values index

/-- Each original assembled curved cap retains its curvature meaning without replacing the independent test programs. -/
example (index : Quadrant) : PolynomialBoundary.Family.Integrates Cells.Integral.capFamily
    (fun point => scaled.curvatureCoefficient.eval
      (Point.environment ((Cells.Integral.capMaps.get index).eval ⟨point.re, point.im⟩)) *
        (Cells.Integral.capExpressions.get index).determinant.eval
          (Point.environment ⟨point.re, point.im⟩)) 64 (Cells.Integral.capPrograms.get index) :=
  Cells.Integral.cap_curvature_integrates scaled values index

/-- The actual original cap chord scale coefficient reads its physical connection at the nonunit chord midpoint. -/
example (index : Quadrant) :
    (Primitive.Pullback.coefficients (Cells.Integral.capExpressions.get index) 0).eval
        (Point.environment (⟨1 / 2, 1⟩ : Point Rational)) =
      -RationalForm.value scaled.forms ((Cells.Integral.capMaps.get index).eval ⟨1 / 2, 1⟩)
        (Cap.Differential.scalePartial (Cells.Integral.preparations.get index) 1) :=
  Cells.Integral.cap_scale_connection scaled values index ⟨1 / 2, 1⟩

/-- The collapsed cap edge has zero physical connection reading through its original forward tangent.

The same retained exact pullback coefficient supplies its actual zero.
No positive source determinant or inverse is asserted on this edge.
-/
example (index : Quadrant) (time : Rational) :
    RationalForm.value scaled.forms ((Cells.Integral.capMaps.get index).eval ⟨0, time⟩)
      (Cap.Differential.timePartial (Cells.Integral.preparations.get index) 0 time) = 0 := by
  have physical := Cells.Integral.cap_time_connection scaled values index ⟨0, time⟩
  have zero := Cap.Pullback.time_zero (Cells.Integral.preparations.get index)
    (Cells.Integral.capMaps_get index) (Cells.Integral.capExpressions.get index) time
  have negative := physical.symm.trans zero
  calc
    _ = -(-RationalForm.value scaled.forms ((Cells.Integral.capMaps.get index).eval ⟨0, time⟩)
        (Cap.Differential.timePartial (Cells.Integral.preparations.get index) 0 time)) := by ring1
    _ = -(0 : Rational) := congrArg (fun reading : Rational => -reading) negative
    _ = 0 := by decide

end TestPurelib.Geometry.SphereIntegral
