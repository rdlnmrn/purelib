module

import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Plane.Point.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix

/-!
# Original stereographic position, tangent and metric construction

The original rational expressions and derivative bank construct actual sphere
positions and induced positive metrics. The fixture adopts the original
metric expression and differential caches, including a point off both axes.
-/

namespace TestPurelib.Geometry.Sphere

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Sphere
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The original off-axis plane point used by the cache construction. -/
private def point : Point Rational := ⟨1, 1⟩

/-- Materialize the original metric partial banks once for the same sphere coefficient field. -/
private def expressions := Field.Expressions.ofMetric Stereographic.metric

/-- Construct the original admitted metric differential from that supplied expression bank. -/
private def data := Field.Differential.ofPoint expressions point (Stereographic.metric_admitted point)

/-- The two original chart coordinate banks and their partials remain defined at every original point. -/
private theorem all_domains (original : Point Rational) (direction : Fin 2) :
    Stereographic.expressions.t.Defined (Point.environment original) ∧
    (Stereographic.partials direction).t.Defined (Point.environment original) :=
  ⟨(Stereographic.expressions_defined original).1,
    (Stereographic.partials_defined original direction).1⟩

/-- The original chart origin reads the south pole. -/
private theorem south_pole : Stereographic.position ⟨0, 0⟩ = ⟨0, 0, -1⟩ := by
  rewrite [Stereographic.position_readback]
  decide

/-- An original unit-radius axis point lies on the actual equator. -/
private theorem equator : Stereographic.position ⟨1, 0⟩ = ⟨1, 0, 0⟩ := by
  rewrite [Stereographic.position_readback]
  decide

/-- The actual off-axis original position has all three nonzero coordinates. -/
private theorem position_value : Stereographic.position point = ⟨2 / 3, 2 / 3, 1 / 3⟩ := by
  rewrite [Stereographic.position_readback]
  decide

/-- The original retained first partial reads the actual off-axis tangent vector. -/
private theorem first_value : Stereographic.tangent point 0 = ⟨2 / 9, -4 / 9, 4 / 9⟩ := by
  rewrite [Stereographic.tangent_first]
  decide

/-- The original retained second partial reads the actual off-axis tangent vector. -/
private theorem second_value : Stereographic.tangent point 1 = ⟨-4 / 9, 2 / 9, 4 / 9⟩ := by
  rewrite [Stereographic.tangent_second]
  decide

/-- The retained original differential adopts the supplied metric expression bank literally. -/
private theorem expressions_retained : data.expressions = expressions := rfl

/-- Its same retained Gram cache equals the form induced by the actual original ambient tangents. -/
private theorem induced_retained : data.form =
    Face.Chart.gram (Stereographic.tangent point 0) (Stereographic.tangent point 1) :=
  data.form_eq.trans (Stereographic.metric_induced point)

/-- The actual induced coefficient cache has density four ninths and no mixed coefficient. -/
private theorem matrix_value : data.form.matrix = ⟨4 / 9, 0, 0, 4 / 9⟩ := by
  rewrite [induced_retained, first_value, second_value]
  decide

/-- The same supplied cache retains the independently computed positive determinant. -/
private theorem determinant_value : data.form.determinant =
    Fraction.Cast.fromInt 16 / Fraction.Cast.fromInt 81 := by
  rewrite [data.form.determinant_eq, matrix_value]
  change (4 / 9 : Rational) * (4 / 9) - 0 * 0 = Fraction.Cast.fromInt 16 / Fraction.Cast.fromInt 81
  decide

/-- Arbitrary original chart points satisfy the actual ambient unit-sphere equation. -/
private theorem unit (original : Point Rational) : (Stereographic.position original).quadrance = 1 :=
  Stereographic.position_unit original

/-- Construct the actual original connection from the same previously retained metric differential. -/
private def connection := Connection.ofDifferential data

/-- Retain its actual rational expression bank from the same original supplied metric partials. -/
private def connectionExpressions := Connection.Expressions.ofPartials expressions

/-- The actual differentiated connection consumes both previously retained metric and connection caches. -/
private def connectionDifferential := Connection.Differential.ofConnection connectionExpressions data rfl connection

/-- Retain the actual original curvature computed from that same differentiated connection. -/
private def curvature := Curvature.ofDifferential connectionDifferential

/-- The genuine computed off-axis sphere curvature is one. -/
private theorem gaussian_value : curvature.gaussian = 1 := Stereographic.gaussian_one curvature

/-- Retain the actual rational curvature expression bank from the same supplied connection expressions. -/
private def curvatureExpressions := Curvature.Expressions.ofConnection connectionExpressions

/-- The same original Gaussian expression has the all-input proved sphere reading at the retained point. -/
private theorem gaussian_expression_value : curvatureExpressions.gaussian.eval (Point.environment point) = 1 :=
  Stereographic.gaussian_expression_one curvatureExpressions curvature

/-- Construct the original scaled forms from the same curvature bank and actual sphere density factor. -/
private def scaled := Connection.Scaled.ofCurvature curvatureExpressions Stereographic.densityFactor.factorization

/-- The same original scaled curvature cache reads the positive off-axis density four ninths. -/
private theorem curvature_density_value : scaled.curvatureCoefficient.eval (Point.environment point) = 4 / 9 := by
  rewrite [Stereographic.scaled_curvature_density scaled curvature, Stereographic.density_eval]
  decide

/-- Its actual exterior partial cache reads minus four ninths with the retained connection sign convention. -/
private theorem exterior_density_value : scaled.exteriorCoefficient.eval (Point.environment point) = -(4 / 9) := by
  rewrite [Stereographic.scaled_exterior_density scaled curvature, Stereographic.density_eval]
  decide

end TestPurelib.Geometry.Sphere
