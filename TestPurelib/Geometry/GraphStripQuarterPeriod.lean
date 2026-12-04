module

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Bounds.Abs

/-! # Finite Euclidean and nonsquare quarter-period observations -/

namespace TestPurelib.Geometry.GraphStripQuarterPeriod

open Purelib.Data.Rat
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

example : (Quadrature.build 1).read 1 = 3 / 2 := by
  rw [Quadrature.read, (Quadrature.build 1).cells_eq, Quadrature.build_depth]
  decide +kernel

example : (Quadrature.build 1).parameterSlope 1 = -(1 / 2) := by
  rw [Quadrature.parameterSlope, (Quadrature.build 1).cells_eq, Quadrature.build_depth]
  decide +kernel

example : (Quadrature.build 1).read 2 = 7 / 6 := by
  rw [Quadrature.read, (Quadrature.build 1).cells_eq, Quadrature.build_depth]
  decide +kernel

example : (Quadrature.build 1).parameterSlope 2 = -(2 / 9) := by
  rw [Quadrature.parameterSlope, (Quadrature.build 1).cells_eq, Quadrature.build_depth]
  decide +kernel

example (saved : Quadrature) :
    Fraction.abs (2 * 1 * saved.parameterSlope 1 + saved.read 1) ≤
      (1 / 2 : Fraction.Rational) ^ saved.depth * ((1 / 2 : Fraction.Rational)⁻¹ ^ 2 * (5 + 3 * 1)) :=
  saved.parameter_law_error (by decide +kernel) (by decide +kernel) (by decide +kernel)

example (saved : Quadrature) :
    Fraction.abs (2 * 2 * saved.parameterSlope 2 + saved.read 2) ≤
      (1 / 2 : Fraction.Rational) ^ saved.depth * ((1 / 2 : Fraction.Rational)⁻¹ ^ 2 * (5 + 3 * 2)) :=
  saved.parameter_law_error (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The original positive comparison interval from the Euclidean to the nonsquare parameter. -/
private def parameterSpan : Interval.Bounds := ⟨1, 2, by decide +kernel⟩

example (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    { saved : Quadrature // Fraction.abs (2 * saved.read 2 ^ 2 - saved.read 1 ^ 2) ≤ tolerance } := by
  let paid := Quadrature.squareAtAccuracy parameterSpan (lower := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tolerance positive
  refine ⟨paid.val, ?_⟩
  have bound := paid.property
  change Fraction.abs (2 * paid.val.read 2 ^ 2 - 1 * paid.val.read 1 ^ 2) ≤ tolerance at bound
  rwa [Fraction.Field.one_mul] at bound

end TestPurelib.Geometry.GraphStripQuarterPeriod
