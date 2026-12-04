module

import Purelib.Geometry.Plane.Point.RationalMap.Curve.Differential

/-! Extract the saved derivative tables of a nonconstant scalar horizontal curve. -/

namespace TestPurelib.Geometry.HorizontalScalarDifferential

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The first coordinate is `t / (t + 1)` and the second is zero. -/
private def map : RationalMap :=
  ⟨⟨Sparse.atom 0, Sparse.add (Sparse.atom 0) (Sparse.constant 1)⟩, RationalFunction.constant 0⟩

/-- The actual restricted curve of the original map. -/
private def horizontal := RationalMap.Horizontal.ofMap map 0

/-- The original curve's supplied derivative cache. -/
private def source : horizontal.curve.Differential := ⟨⟨[1]⟩, by decide, ⟨[1]⟩, by decide⟩

/-- Extract the original horizontal tables from those supplied caches. -/
private def extracted := RationalMap.Horizontal.Differential.ofCurve horizontal source (by decide) (by decide)

example : extracted.firstNumerator = source.numeratorDerivative := by rfl
example : extracted.firstDenominator = source.denominatorDerivative := by rfl
example : extracted.secondNumerator = (0 : DensePolynomial Canonical) := by rfl
example : extracted.secondDenominator = (0 : DensePolynomial Canonical) := by rfl
example : extracted.firstNumerator = (⟨[1]⟩ : DensePolynomial Canonical) := by rfl
example : extracted.firstDenominator = (⟨[1]⟩ : DensePolynomial Canonical) := by rfl

end TestPurelib.Geometry.HorizontalScalarDifferential
