module

import Purelib.Geometry.Plane.Point.RationalMap.Curve.Differential
import Purelib.RationalFunctions.Multivariate.Basic

/-! The horizontal differential uses the original nonlinear map and its four actual derivative tables. -/

namespace TestPurelib.Geometry.MetricTransportHorizontalDifferential

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original horizontal map has coordinates `t` and `t²`. -/
private def map : RationalMap :=
  ⟨RationalFunction.coordinate 0, RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.coordinate 0)⟩

/-- Restrict that same map and retain its original curve. -/
private def horizontal := RationalMap.Horizontal.ofMap map 0

/-- Compute the actual four derivative tables and the differential of that original curve. -/
private def differential := horizontal.differential

example : differential.firstNumerator = (⟨[1]⟩ : DensePolynomial Canonical) := by decide
example : differential.firstDenominator = (⟨[]⟩ : DensePolynomial Canonical) := by decide
example : differential.secondNumerator = (⟨[2, 0]⟩ : DensePolynomial Canonical) := by decide
example : differential.secondDenominator = (⟨[]⟩ : DensePolynomial Canonical) := by decide

example : differential.curve.numeratorDerivative =
    (⟨[⟨0, 2⟩, 1]⟩ : DensePolynomial Canonical) := by decide
example : differential.curve.denominatorDerivative = (⟨[]⟩ : DensePolynomial Canonical) := by decide

example : horizontal.curve.Differential := differential.curve

example : differential.curve.numeratorDerivative =
    (differential.firstNumerator * horizontal.secondDenominator +
      horizontal.firstNumerator * differential.secondDenominator) +
      DensePolynomial.scale (⟨0, 1⟩ : Canonical)
        (differential.secondNumerator * horizontal.firstDenominator +
          horizontal.secondNumerator * differential.firstDenominator) :=
  differential.curve_numerator

example : differential.curve.denominatorDerivative =
    differential.firstDenominator * horizontal.secondDenominator +
      horizontal.firstDenominator * differential.secondDenominator :=
  differential.curve_denominator

/-- Two original nonconstant denominators exercise the genuine common product. -/
private def rationalMap : RationalMap :=
  ⟨⟨Sparse.atom 0, Sparse.add (Sparse.atom 0) (Sparse.constant 1)⟩,
    ⟨Sparse.mul (Sparse.atom 0) (Sparse.atom 0), Sparse.add (Sparse.atom 0) (Sparse.constant 2)⟩⟩

/-- Retain the original rational restrictions and their computed differential. -/
private def rationalHorizontal := RationalMap.Horizontal.ofMap rationalMap 0

/-- Adopt concrete derivative tables for the same rational horizontal curve. -/
private def rationalDifferential :=
  RationalMap.Horizontal.Differential.ofTables rationalHorizontal
    ⟨[1]⟩ ⟨[1]⟩ ⟨[2, 0]⟩ ⟨[1]⟩ (by decide) (by decide) (by decide) (by decide)

example : rationalDifferential.firstNumerator = (⟨[1]⟩ : DensePolynomial Canonical) := by decide
example : rationalDifferential.firstDenominator = (⟨[1]⟩ : DensePolynomial Canonical) := by decide
example : rationalDifferential.secondNumerator = (⟨[2, 0]⟩ : DensePolynomial Canonical) := by decide
example : rationalDifferential.secondDenominator = (⟨[1]⟩ : DensePolynomial Canonical) := by decide
example : rationalDifferential.curve.numeratorDerivative =
    (⟨[⟨0, 3⟩, ⟨2, 2⟩, 2]⟩ : DensePolynomial Canonical) := by decide
example : rationalDifferential.curve.denominatorDerivative = (⟨[2, 3]⟩ : DensePolynomial Canonical) := by decide
example : rationalHorizontal.curve.Differential := rationalDifferential.curve

end TestPurelib.Geometry.MetricTransportHorizontalDifferential
