module
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Bounds

namespace TestPurelib.Geometry.MetricTransportVariation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
open Purelib.Geometry.Plane.Metric.Field.DeterminantFactor (Factorization)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Arbitrary original physical data consumes pointwise variation without a secant certificate. -/
example {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (source : RationalMap.Horizontal base 0) (sourceDifferential : source.curve.Differential)
    (normalizer : RationalFunction 2)
    (circle : (Circle.quadratic parameter).Differential)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Step.Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (value : Physical metric density base parameter normalizer rotationMap initial)
    (time : Rational) (baseDefined : base.Defined ⟨time, 0⟩)
    (initialCoefficient : Rational) (initialPositive : 0 < initialCoefficient)
    (target : RationalFunction 2) (targetOriginal : target = normalizerTarget metric base initialCoefficient)
    (count : Nat) (residualBudget defectBudget : Rational)
    (paid : RationalFunction.SquareRoot.RefinementBounds count 0
      (environment (⟨time, 0⟩ : Point Rational)) target normalizer residualBudget defectBudget)
    (upper : Rational) (targetBound : target.eval (environment (⟨time, 0⟩ : Point Rational)) ≤ upper)
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted) (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨time, 0⟩)))
    (metricFloor : Rational) (floorPositive : 0 < metricFloor) (floorBound : metricFloor ≤ data.form.matrix.a)
    (secantFloor secantBound : Rational)
    (variation : (frame.map.matrix.d / data.form.matrix.a *
      (connection.along ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩).c - frozen) ^ 2 ≤
        (time - start) ^ 2 * (secantBound / (secantFloor * secantFloor))) :
    let velocity : Point Rational := ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
    let position : Point Rational := ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩
    let derivative : Point Rational := ⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩
    let angularBudget := 2 * ((time - start) ^ 2 * (secantBound / (secantFloor * secantFloor)) +
      parameter ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4)
    data.form.quadrance (connection.covariantDerivative velocity position derivative) ≤
      ((⟨initial.x, initial.y⟩ : Pair Rational parameter).norm / metricFloor) *
        (quarterRadius defectBudget count +
          parameter * (upper + quarterRadius residualBudget count) * angularBudget) := by
  exact value.covariant_of_variation_le factor source sourceDifferential normalizer circle frozen start
    rotation rotationMap rotationOriginal initial time baseDefined initialCoefficient initialPositive target
    targetOriginal
    count residualBudget defectBudget paid upper targetBound data connection parameterMap frame densityOriginal
    densityDefined metricFloor floorPositive floorBound secantFloor secantBound variation

end TestPurelib.Geometry.MetricTransportVariation
