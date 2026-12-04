module

import Purelib.Geometry.Plane.Point.RationalMap.Curve.MatrixAction
import Purelib.RationalFunctions.Multivariate.Basic

/-! The original nonconstant coordinate quotients supply both operand tables. -/

namespace TestPurelib.Geometry.HorizontalCoordinateTables

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Both original coordinate quotients have nonconstant numerator and denominator. -/
private def map : RationalMap :=
  ⟨⟨Sparse.atom 0, Sparse.add (Sparse.atom 0) (Sparse.constant 1)⟩,
    ⟨Sparse.mul (Sparse.atom 0) (Sparse.atom 0), Sparse.add (Sparse.atom 0) (Sparse.constant 2)⟩⟩

/-- The original map's retained horizontal restriction. -/
private def horizontal := RationalMap.Horizontal.ofMap map 0

/-- Four independently supplied derivative tables for that same retained restriction. -/
private def differential :=
  RationalMap.Horizontal.Differential.ofTables horizontal
    ⟨[1]⟩ ⟨[1]⟩ ⟨[2, 0]⟩ ⟨[1]⟩ (by decide) (by decide) (by decide) (by decide)

/-- Both coordinate operands use that supplied bank. -/
private def tables := RationalMap.Horizontal.coordinateTables horizontal differential

example : tables.1.numerator.value = horizontal.firstNumerator := rfl
example : tables.1.denominator.value = horizontal.firstDenominator := rfl
example : tables.2.numerator.value = horizontal.secondNumerator := rfl
example : tables.2.denominator.value = horizontal.secondDenominator := rfl
example : tables.1.numerator.derivative = differential.firstNumerator := rfl
example : tables.1.denominator.derivative = differential.firstDenominator := rfl
example : tables.2.numerator.derivative = differential.secondNumerator := rfl
example : tables.2.denominator.derivative = differential.secondDenominator := rfl

example : tables.1.numerator.value = RationalMap.Horizontal.restricted 0 map.x.numerator :=
  RationalMap.Horizontal.coordinateTables_firstNumerator_restriction horizontal differential
example : tables.1.denominator.value = RationalMap.Horizontal.restricted 0 map.x.denominator :=
  RationalMap.Horizontal.coordinateTables_firstDenominator_restriction horizontal differential
example : tables.2.numerator.value = RationalMap.Horizontal.restricted 0 map.y.numerator :=
  RationalMap.Horizontal.coordinateTables_secondNumerator_restriction horizontal differential
example : tables.2.denominator.value = RationalMap.Horizontal.restricted 0 map.y.denominator :=
  RationalMap.Horizontal.coordinateTables_secondDenominator_restriction horizontal differential

example : tables.1.numerator.derivative = (⟨[1]⟩ : DensePolynomial Canonical) := rfl
example : tables.1.denominator.derivative = (⟨[1]⟩ : DensePolynomial Canonical) := rfl
example : tables.2.numerator.derivative = (⟨[2, 0]⟩ : DensePolynomial Canonical) := rfl
example : tables.2.denominator.derivative = (⟨[1]⟩ : DensePolynomial Canonical) := rfl

end TestPurelib.Geometry.HorizontalCoordinateTables
