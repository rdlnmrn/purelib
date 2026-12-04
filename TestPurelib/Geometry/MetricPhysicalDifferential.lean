module

import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

/-!
# Physical coframe table consumer

These clients use the original horizontal derivative bank and supplied
coordinate tables to construct the inverse and physical field caches.
-/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
open Purelib.RationalFunctions.Multivariate (RationalFunction)

example (metric : Field) (density : RationalFunction 2) {base : RationalMap}
    (source : RationalMap.Horizontal base 0) (differential : source.Differential) :
    (inverseAlongTables metric density source differential).a =
      RationalMap.Horizontal.ExpressionTables.compose
        (Field.DeterminantFactor.inverseFrameExpressions metric density).a (environment base)
        (Fin.cases (RationalMap.Horizontal.coordinateTables source differential).1
          (fun _ => (RationalMap.Horizontal.coordinateTables source differential).2)) := (rfl)

example (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (parameter : Rational) (normalizer : RationalFunction 2) (rotation : RationalMap)
    (initial : Purelib.Geometry.Plane.Point Rational)
    (source : RationalMap.Horizontal base 0) (differential : source.Differential)
    (first : RationalMap.Horizontal.ExpressionTables 0 (coordinates parameter normalizer rotation initial).x)
    (second : RationalMap.Horizontal.ExpressionTables 0 (coordinates parameter normalizer rotation initial).y) :
    (prepareWithTables metric density base parameter normalizer rotation initial
      source differential first second).field.val =
      RationalMap.matrixAction (inverseAlong metric density base)
        (coordinates parameter normalizer rotation initial) := (rfl)

example (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (parameter : Rational) (normalizer : RationalFunction 2) (rotation : RationalMap)
    (initial : Purelib.Geometry.Plane.Point Rational)
    (source : RationalMap.Horizontal base 0) (differential : source.Differential)
    (first : RationalMap.Horizontal.ExpressionTables 0 (coordinates parameter normalizer rotation initial).x)
    (second : RationalMap.Horizontal.ExpressionTables 0 (coordinates parameter normalizer rotation initial).y) :
    let value := prepareWithTables metric density base parameter normalizer rotation initial
      source differential first second
    let coefficients := inverseAlongTables metric density source differential
    let rows := RationalMap.Horizontal.matrixActionTables (inverseAlong metric density base)
      (coordinates parameter normalizer rotation initial) 0 coefficients.a coefficients.b
      coefficients.c coefficients.d first second
    value.differential.denominatorDerivative =
      rows.1.denominator.derivative * value.horizontal.secondDenominator +
        value.horizontal.firstDenominator * rows.2.denominator.derivative := (rfl)

example {scale : RationalFunction 2} {base : RationalMap} {scalar frozen start : Rational}
    {rotationFactory : Rational → Rational → Purelib.RationalFunctions.Curve.RationalCurve}
    {normalizerSource : RationalMap}
    (values : Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Values
      scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) :
    (values.normalizerTables zero).numerator.derivative = values.normalizerDifferential.numeratorDerivative :=
  values.normalizerTables_numerator zero

example {scale : RationalFunction 2} {base : RationalMap} {scalar frozen start : Rational}
    {rotationFactory : Rational → Rational → Purelib.RationalFunctions.Curve.RationalCurve}
    {normalizerSource : RationalMap}
    (values : Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Values
      scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) :
    (values.normalizerTables zero).denominator.derivative = values.normalizerDifferential.denominatorDerivative :=
  values.normalizerTables_denominator zero

example {scale : RationalFunction 2} {base : RationalMap} {scalar frozen start : Rational}
    {rotationFactory : Rational → Rational → Purelib.RationalFunctions.Curve.RationalCurve}
    {normalizerSource : RationalMap}
    (metric : Field) (density : RationalFunction 2)
    (values : Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Values
      scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0)
    (parameter : Rational) (rotation : RationalMap) (initial : Purelib.Geometry.Plane.Point Rational)
    (source : RationalMap.Horizontal base 0) (differential : source.Differential)
    (first : RationalMap.Horizontal.ExpressionTables 0 rotation.x)
    (second : RationalMap.Horizontal.ExpressionTables 0 rotation.y) :
    let value := prepareWithValues metric density values zero parameter rotation initial
      source differential first second
    let coordinateTables := coordinateTablesOfValues values zero parameter rotation initial first second
    let coefficients := inverseAlongTables metric density source differential
    let rows := RationalMap.Horizontal.matrixActionTables (inverseAlong metric density base)
      (coordinates parameter
        normalizerSource.x rotation initial)
      0 coefficients.a coefficients.b coefficients.c coefficients.d coordinateTables.1 coordinateTables.2
    value.differential.denominatorDerivative =
      rows.1.denominator.derivative * value.horizontal.secondDenominator +
        value.horizontal.firstDenominator * rows.2.denominator.derivative := (rfl)

example {scale : RationalFunction 2} {base : RationalMap} {scalar frozen start : Rational}
    {rotationFactory : Rational → Rational → Purelib.RationalFunctions.Curve.RationalCurve}
    (metric : Field) (counts : Rational → Nat)
    (values : Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Values
      scale base scalar frozen start rotationFactory (newtonFamily metric base counts start)) :
    (values.normalizerTables (newtonFamily_y metric base counts start)).numerator.derivative =
      values.normalizerDifferential.numeratorDerivative :=
  values.normalizerTables_numerator (newtonFamily_y metric base counts start)
