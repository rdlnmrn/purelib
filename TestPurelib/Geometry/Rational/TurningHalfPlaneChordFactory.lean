module

import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import client of the original unit-parameter chord factory. -/

namespace TestPurelib.Geometry.Rational.TurningHalfPlaneChordFactory

open Purelib
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Data.Rat.Geometric

variable {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop}
variable {interval : Interval.Bounds} {cover : Path.Cover prepared.edge interval}
variable {leaves : List (Path.Cover.Leaf prepared.edge)}
variable {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
variable {floor upper numeratorFactor : Rational}
variable {bank : CoverSources prepared interval cover leaves physical raw floor upper numeratorFactor}
variable (unit : Chords bank 1) (index : Fin leaves.length)
variable (domain : ∀ time, (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0)
variable (expression : RationalPolynomial)
variable (expressionOriginal : expression = Line.turningExpression (unit.first index) (unit.last index) 1 0 1)
variable (ceiling : Rational)
variable (ceilingOriginal : ceiling =
  (⟨(unit.first index).re, (unit.first index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm +
    (⟨(unit.last index).re, (unit.last index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm)
variable (numeratorBound : Rational)
variable (numeratorOriginal : numeratorBound = ((1 - 0) *
  ((unit.first index).re * (unit.last index).im - (unit.first index).im * (unit.last index).re)) ^ 2)
variable (reciprocal : Rational) (reciprocalOriginal : reciprocal = ceiling⁻¹)
variable (scaledNumerator residual : ScalarPolynomial)
variable (scaledOriginal : scaledNumerator = Polynomial.Ascending.Rational.Basic.scale reciprocal expression.numerator)
variable (residualOriginal : residual = Polynomial.Ascending.Rational.Reciprocal.residual
  expression.denominator reciprocal)
variable (block : Nat) (blockOriginal : block = Contraction.block (min 1 1 * unit.minima index) ceiling)

example :
    let source := unit.prepareQuadraticSource index (by decide) domain expression expressionOriginal
      ceiling ceilingOriginal numeratorBound numeratorOriginal reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal
    source.reciprocal = reciprocal ∧ source.scaledNumerator = scaledNumerator ∧ source.residual = residual ∧
      source.block = block ∧
    segmentProgramOriginal (unit.source index) (unit.cell index)
      ⟨⟨unit.first index, unit.last index, unit.curves index, unit.preparations.get index,
          unit.pivots index, unit.minima index⟩,
        ⟨unit.first_point index, unit.last_point index, domain, unit.curves_original index,
          unit.pivots_source index, unit.minima_source index⟩⟩
      ⟨ceiling, unit.unitQuadraticSource_ceiling index ceiling ceilingOriginal,
        expression, expressionOriginal, numeratorBound, numeratorOriginal⟩
      ⟨⟨reciprocal, scaledNumerator, residual, block⟩,
        ⟨reciprocalOriginal, scaledOriginal, residualOriginal,
          by simpa only [min_self, Data.Rat.Fraction.Field.one_mul] using blockOriginal⟩⟩
      source.program := by
  have fields := unit.prepareQuadraticSource_original index (by decide) domain expression expressionOriginal
    ceiling ceilingOriginal numeratorBound numeratorOriginal reciprocal reciprocalOriginal
    scaledNumerator residual scaledOriginal residualOriginal block blockOriginal
  exact ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2,
    unit.prepareQuadraticSource_unit_original index domain expression expressionOriginal
      ceiling ceilingOriginal numeratorBound numeratorOriginal reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal⟩

end TestPurelib.Geometry.Rational.TurningHalfPlaneChordFactory
