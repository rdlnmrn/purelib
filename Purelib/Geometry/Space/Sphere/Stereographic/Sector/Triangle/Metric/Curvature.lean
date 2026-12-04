module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Curvature.Pullback
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Plane.Point.RationalMap

/-! # Gaussian curvature of the original compact spherical field -/

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The retained compact metric's Gaussian expression reads one at every admitted point.

The original positive compact determinant proves that the native chart
differential is invertible at the same point. Its actual third derivatives
and three metric coefficient identities transfer the stereographic Gaussian
curvature to the supplied original compact expression.
-/
public theorem compactMetric_gaussian_one_of_admitted (index : Quadrant)
    {partials : Field.Expressions (compactMetric index)}
    {connection : Connection.Expressions (compactMetric index) partials}
    (curvature : Curvature.Expressions connection) (point : Point Rational)
    (compactAdmitted : (compactMetric index).Admitted point) :
    curvature.gaussian.eval (environment point) = 1 := by
  let chart := RationalMap.Expressions.ofMap (toSector index)
  let pullback := Field.Pullback.ofMap Stereographic.metric chart
  have defined := toSector_defined index point
  have targetDomain := (Stereographic.metric_admitted ((toSector index).eval point)).1
  have sourceDomain := pullback.source_defined point defined targetDomain
  obtain ⟨xx, xy, yy⟩ := source_compact_identities index chart pullback
  have forms : pullback.source.formAt point = (compactMetric index).formAt point := by
    apply Gram.eq_of_matrix_eq
    exact Matrix.ext (xx.eval _ sourceDomain.1 compactAdmitted.1.1)
      (xy.eval _ sourceDomain.2.1 compactAdmitted.1.2.1)
      (xy.eval _ sourceDomain.2.1 compactAdmitted.1.2.1)
      (yy.eval _ sourceDomain.2.2 compactAdmitted.1.2.2)
  have nonzero : chart.determinant.eval (environment point) ≠ 0 := by
    intro zero
    let targetDeterminant := (Stereographic.metric.formAt ((toSector index).eval point)).determinant
    let jacobian := chart.determinant.eval (environment point)
    have determinant : (pullback.source.formAt point).determinant = jacobian * jacobian * targetDeterminant :=
      pullback.source_determinant point defined targetDomain
    have vanishes : jacobian * jacobian * targetDeterminant = 0 :=
      (congrArg (fun factor : Rational => factor * factor * targetDeterminant) zero).trans
        ((congrArg (· * targetDeterminant) (Fraction.Field.zero_mul_direct 0)).trans
          (Fraction.Field.zero_mul_direct _))
    have sameDeterminant := congrArg (fun form : Gram Rational => form.determinant) forms
    exact compactAdmitted.2.2.ne' (sameDeterminant.symm.trans (determinant.trans vanishes))
  let data := RationalMap.Differential.ofPoint chart point ⟨defined, nonzero⟩
  let targetAdmitted := Stereographic.metric_admitted data.image
  let sourceAdmitted := pullback.source_admitted data targetAdmitted
  let targetConnection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric Stereographic.metric)
  let sourceConnection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric pullback.source)
  let target := Curvature.Values.ofExpressions targetConnection data.image targetAdmitted
  let source := Curvature.Values.ofExpressions sourceConnection point sourceAdmitted
  let compact := Curvature.Values.ofExpressions connection point compactAdmitted
  let third := RationalMap.ThirdDerivatives.ofExpressions chart
  let thirdValues := RationalMap.ThirdDerivatives.Values.ofPoint third data
  have nativeOne : source.curvature.gaussian = 1 :=
    (Curvature.gaussian_pullback data pullback third thirdValues target.differential source.differential
      source.curvature target.curvature).trans (Stereographic.gaussian_one target.curvature)
  have same := Curvature.gaussian_eq_of_identities source.curvature compact.curvature xx xy yy
  exact (curvature.gaussian_eval compact.curvature).trans (same.symm.trans nativeOne)

/-- The retained compact metric's Gaussian expression reads one throughout its original sector triangle. -/
public theorem compactMetric_gaussian_one (index : Quadrant)
    {partials : Field.Expressions (compactMetric index)}
    {connection : Connection.Expressions (compactMetric index) partials}
    (curvature : Curvature.Expressions connection) (point : Point Rational)
    (inside : Contains index point) :
    curvature.gaussian.eval (environment point) = 1 :=
  let chart := RationalMap.Expressions.ofMap (toSector index)
  let pullback := Field.Pullback.ofMap Stereographic.metric chart
  compactMetric_gaussian_one_of_admitted index curvature point
    (compactMetric_admitted_on index chart pullback point inside)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
