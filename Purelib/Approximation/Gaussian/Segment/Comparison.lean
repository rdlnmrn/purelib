module

public import Purelib.Approximation.Gaussian.Segment.Increment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Finite comparison of first-order segment increments

Two original functions supply their displayed first-order coefficients and
uniform quadratic remainder bounds. Finite midpoint refinement removes
those remainders from the comparison of their actual endpoint increments.
No derivative identity or endpoint comparison is assumed.
-/

public section

namespace Purelib.Approximation.Gaussian.Segment.Comparison

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Uniform first-order coefficient agreement controls actual increments of the two original functions.

Each function retains its own quadratic remainder on the same original
interval. The resulting bound contains only the displayed coefficient
error; finite subdivision eliminates the two remainder terms.
-/
theorem difference_increment_le (left right leftCoefficient rightCoefficient : Rational → Canonical)
    (interval : Purelib.Data.Rat.Interval.Bounds) (leftRemainder rightRemainder bound : Rational)
    (leftNonnegative : 0 ≤ leftRemainder) (rightNonnegative : 0 ≤ rightRemainder)
    (leftTaylor : ∀ {x y}, interval.Contains x → interval.Contains y →
      Norm.Basic.normSq (left x - left y - leftCoefficient y * (⟨x - y, 0⟩ : Canonical)) ≤
        leftRemainder * (x - y) ^ 4)
    (rightTaylor : ∀ {x y}, interval.Contains x → interval.Contains y →
      Norm.Basic.normSq (right x - right y - rightCoefficient y * (⟨x - y, 0⟩ : Canonical)) ≤
        rightRemainder * (x - y) ^ 4)
    (coefficientBound : ∀ parameter, interval.Contains parameter →
      Norm.Basic.normSq (leftCoefficient parameter - rightCoefficient parameter) ≤ bound)
    {first last : Rational} (firstInside : interval.Contains first) (lastInside : interval.Contains last) :
    Norm.Basic.normSq ((left first - left last) - (right first - right last)) ≤
      2 * bound * (first - last) ^ 2 := by
  let value := fun parameter => left parameter - right parameter
  let remainder := 4 * (leftRemainder + rightRemainder)
  have remainderNonnegative : 0 ≤ remainder := Arithmetic.mul_nonneg_direct
    (by decide) (Arithmetic.add_le_add_direct leftNonnegative rightNonnegative)
  have localBound {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
      Norm.Basic.normSq (value x - value y) ≤
        (2 * bound) * (x - y) ^ 2 + remainder * (x - y) ^ 4 := by
    let leftError := left x - left y - leftCoefficient y * (⟨x - y, 0⟩ : Canonical)
    let rightError := right x - right y - rightCoefficient y * (⟨x - y, 0⟩ : Canonical)
    let linear := (leftCoefficient y - rightCoefficient y) * (⟨x - y, 0⟩ : Canonical)
    have residual : Norm.Basic.normSq (leftError - rightError) ≤
        2 * (leftRemainder + rightRemainder) * (x - y) ^ 4 := by
      calc
        _ ≤ 2 * (Norm.Basic.normSq leftError + Norm.Basic.normSq rightError) :=
          Norm.Bounds.normSq_sub_le_two _ _
        _ ≤ 2 * (leftRemainder * (x - y) ^ 4 + rightRemainder * (x - y) ^ 4) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_direct (leftTaylor xInside yInside)
              (rightTaylor xInside yInside)) (by decide)
        _ = _ := by ring1
    have linearBound : Norm.Basic.normSq linear ≤ bound * (x - y) ^ 2 := by
      rewrite [Norm.Basic.normSq_mul]
      have coordinateNorm : Norm.Basic.normSq (⟨x - y, 0⟩ : Canonical) = (x - y) ^ 2 := by
        change (x - y) ^ 2 + (0 : Rational) ^ 2 = _
        ring1
      rewrite [coordinateNorm]
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct
        (coefficientBound y yInside) (Arithmetic.sq_nonneg_direct _)
    have identity : value x - value y = (leftError - rightError) + linear := by
      dsimp only [value, leftError, rightError, linear]
      ring1
    rewrite [identity]
    calc
      _ ≤ 2 * (Norm.Basic.normSq (leftError - rightError) + Norm.Basic.normSq linear) :=
        Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * (2 * (leftRemainder + rightRemainder) * (x - y) ^ 4 + bound * (x - y) ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct residual linearBound) (by decide)
      _ = _ := by dsimp only [remainder]; ring1
  have estimate := Increment.remove_quartic value interval (2 * bound) remainder
    remainderNonnegative localBound firstInside lastInside
  have identity : (left first - left last) - (right first - right last) = value first - value last := by
    dsimp only [value]
    ring1
  rewrite [identity]
  exact estimate

end Purelib.Approximation.Gaussian.Segment.Comparison
