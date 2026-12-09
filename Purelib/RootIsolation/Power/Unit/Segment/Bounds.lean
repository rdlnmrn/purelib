module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Power.Gaussian
public import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Box.Residual
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic

/-! Norm and distance bounds along unit-circle chords for `Z^d - w`. -/

public section

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data
open Purelib
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Power.Unit.Segment.Bounds

open Purelib.Data.Gaussian

/-- Every point of the segment joining two points in the same robust box has power residual at most one over 32. -/
theorem unitRobustSegment_residual_le
    {parameter start finish : Gaussian.Basic.Canonical}
    (parameterNonzero : parameter ≠ 0)
    (parameterUnit : normSq parameter = 1)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value)
    (startInside : (Power.Unit.Box.unitRobustBox parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).Contains start)
    (finishInside : (Power.Unit.Box.unitRobustBox parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).Contains finish)
    {time : Fraction.Rational} (timeInside : (0 : Fraction.Rational) ≤ time ∧ time ≤ 1) :
    normSq ((Affine.line start (finish - start) time) ^
        degree.value - parameter) ≤ (1 / 32 : Fraction.Rational) := open Purelib.Polynomial in by
  let point := Affine.line start (finish - start) time
  have pointInside : (Power.Unit.Box.unitRobustBox parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).Contains point :=
    Box.contains_line startInside finishInside timeInside
  have residual := Power.Unit.Box.Residual.unitRobustBox_residual_le parameterNonzero parameterUnit
    degree degreeAtLeastTwo index pointInside
  rw [Purelib.Polynomial.Power.Gaussian.rootPolynomial_eval] at residual
  exact residual

/-- Every point of that retained robust-box segment has norm-to-the-degree at least one quarter. -/
theorem unitRobustSegment_power_lower
    {parameter start finish : Gaussian.Basic.Canonical}
    (parameterNonzero : parameter ≠ 0)
    (parameterUnit : normSq parameter = 1)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin degree.value)
    (startInside : (Power.Unit.Box.unitRobustBox parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).Contains start)
    (finishInside : (Power.Unit.Box.unitRobustBox parameterNonzero parameterUnit degree
      degreeAtLeastTwo index).Contains finish)
    {time : Fraction.Rational} (timeInside : (0 : Fraction.Rational) ≤ time ∧ time ≤ 1) :
    (1 / 4 : Fraction.Rational) ≤
      normSq (Affine.line start (finish - start) time) ^
        degree.value := by
  apply Gaussian.Power.Residual.Bounds.one_fourth_le_normSq_power_of_residual_le_quarter parameterUnit
  exact (unitRobustSegment_residual_le parameterNonzero parameterUnit degree
    degreeAtLeastTwo index startInside finishInside timeInside).trans
      Fraction.Order.one_over_thirty_two_le_one_over_four

end Purelib.RootIsolation.Power.Unit.Segment.Bounds

end
