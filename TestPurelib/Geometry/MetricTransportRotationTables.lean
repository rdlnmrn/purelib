module

import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step

/-! A concrete frozen rotation adopts its original retained differential tables. -/

namespace TestPurelib.Geometry.MetricTransportRotationTables

open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Components

/-- A concrete source map for the original transport value constructor. -/
private def source : RationalMap := ⟨RationalFunction.constant 0, RationalFunction.constant 0⟩

/-- The original quadratic frozen-rotation values, including their retained derivative caches. -/
private def values := Step.Values.ofMap (RationalFunction.constant 1) source 1 1 0 (Step.Gram.rotation 1)

/-- Prepare the same retained rotation with its original differential. -/
private def rotation := RationalCurve.Turning.Prepared.ofDifferential values.rotationDifferential 0 1

example : rotation.differential = values.rotationDifferential := rfl

example : rotation.edgeDerivativeTables = rotation.edge.derivatives := rotation.edgeDerivativeTables_eq

example : rotation.realDerivativeTable =
    let nr := realPart values.rotation.numerator
    let ni := imagPart values.rotation.numerator
    let dr := realPart values.rotation.denominator
    let di := imagPart values.rotation.denominator
    let nr' := realPart values.rotationDifferential.numeratorDerivative
    let ni' := imagPart values.rotationDifferential.numeratorDerivative
    let dr' := realPart values.rotationDifferential.denominatorDerivative
    let di' := imagPart values.rotationDifferential.denominatorDerivative
    nr' * dr + ni' * di + nr * dr' + ni * di' := rfl

example : rotation.realDerivativeTable = Dense.Derivative.derivative rotation.edge.realPart :=
  rotation.realDerivativeTable_eq

example : rotation.imaginaryDerivativeTable = Dense.Derivative.derivative rotation.edge.imagPart :=
  rotation.imaginaryDerivativeTable_eq

example : rotation.denominatorDerivativeTable =
    Dense.Derivative.derivative (Coordinates.denominatorNormSq values.rotation) :=
  rotation.denominatorDerivativeTable_eq

end TestPurelib.Geometry.MetricTransportRotationTables
