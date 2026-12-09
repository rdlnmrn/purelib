module

public import Purelib.Polynomial.Winding.Polygon.Power
public import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Polynomial.Dense.Gaussian.Path.Components.Bounds
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Gaussian.Path.Components.Nonzero
import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Bounds
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Sharp raw-index bounds of the original powered affine chord

The original path-coordinate producer supplies both coefficient counts.
The same positive chord floor supplies the two nonzero endpoint pairs,
so the finite signed-chain bound applies to the actual nonlinear power
program, with the original source, target and zero-to-one clock.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Power

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)
open Purelib.Data.Gaussian.Power (pow_ne_zero_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower coordinatePositivePower_eval)
open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant gaussianConstant_eval)

/-- One original affine chord under its positive coordinate power has raw doubled index bounded by twice that power.

Both actual coordinate counts come from the same affine Horner producer.
The existing power-clearance construction derives both endpoint nonzero
pairs internally from the original positive chord floor. Endpoint axes
and stationary chords retain their original half-jump conventions.
-/
theorem segment_doubledWinding_bounds (first last : Canonical)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (Affine.line first (last - first) time))
    (exponent : Nat) :
    -((2 * (exponent + 1) : Nat) : Int) ≤
        (Segment.segment (coordinatePositivePower exponent) first last).doubledWinding ∧
      (Segment.segment (coordinatePositivePower exponent) first last).doubledWinding ≤
        ((2 * (exponent + 1) : Nat) : Int) := by
  have counts := Components.coordinatePositivePower_counts exponent first (last - first)
  let clearance := edgePowerClearance floor positive (first, last) lower exponent
  have firstPair := clearance.eval_ne_zero (x := 0) ⟨by decide, by decide⟩
  have lastPair := clearance.eval_ne_zero (x := 1) ⟨by decide, by decide⟩
  exact Dense.Rational.CauchyIndex.Bounds.cauchyIndex2_bounds_of_counts
    (Components.pathReal (coordinatePositivePower exponent) first (last - first))
    (Components.pathImag (coordinatePositivePower exponent) first (last - first))
    0 1 (exponent + 1) counts.1 counts.2 firstPair lastPair

/-- The actual mth coordinate-power chord keeps the sharp signed two-m envelope for every positive m.

Only the scalar predecessor-plus-one identity is transported. The original
polynomial, chord endpoints, clock, positive floor and half-jumps remain fixed.
-/
theorem segment_power_doubledWinding_bounds (power : Nat) (powerPositive : 0 < power)
    (first last : Canonical) (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (Affine.line first (last - first) time)) :
    -((2 * power : Nat) : Int) ≤
        (Segment.segment (coordinatePositivePower (power - 1)) first last).doubledWinding ∧
      (Segment.segment (coordinatePositivePower (power - 1)) first last).doubledWinding ≤
        ((2 * power : Nat) : Int) := by
  have degreeRead : power - 1 + 1 = power := by omega0
  have original := segment_doubledWinding_bounds first last floor positive lower (power - 1)
  exact Eq.mp (congrArg (fun degree : Nat =>
    -((2 * degree : Nat) : Int) ≤
        (Segment.segment (coordinatePositivePower (power - 1)) first last).doubledWinding ∧
      (Segment.segment (coordinatePositivePower (power - 1)) first last).doubledWinding ≤
        ((2 * degree : Nat) : Int)) degreeRead) original

/-- A nonzero constant multiple of the original positive-power chord has the same sharp index envelope.

The actual left product retains both original affine coordinate tables.
Its endpoint pairs are nonzero by the same positive chord floor and the
displayed nonzero constant, so the finite count bound applies directly.
-/
theorem segment_constant_doubledWinding_bounds (factor : Canonical) (factorNonzero : factor ≠ 0)
    (first last : Canonical) (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (Affine.line first (last - first) time))
    (exponent : Nat) :
    -((2 * (exponent + 1) : Nat) : Int) ≤
        (Segment.segment (gaussianConstant factor * coordinatePositivePower exponent) first last).doubledWinding ∧
      (Segment.segment (gaussianConstant factor * coordinatePositivePower exponent) first last).doubledWinding ≤
        ((2 * (exponent + 1) : Nat) : Int) := by
  have counts := Components.constant_mul_coordinatePositivePower_counts factor exponent first (last - first)
  have nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      (gaussianConstant factor * coordinatePositivePower exponent).eval
        (Affine.line first (last - first) time) ≠ 0 := by
    have pointNonzero : Affine.line first (last - first) time ≠ 0 := by
      intro zero
      have impossible := positive.trans_le (lower time inside)
      rewrite [zero, normSq_zero] at impossible
      exact (by decide : ¬ (0 : Rational) < 0) impossible
    rewrite [Dense.Basic.DensePolynomial.eval_mul, gaussianConstant_eval, coordinatePositivePower_eval]
    exact mul_ne_zero_direct factorNonzero (pow_ne_zero_direct _ pointNonzero _)
  have firstPair := Components.Nonzero.ofLine_coordinatePair_ne_zero
    (gaussianConstant factor * coordinatePositivePower exponent) first (last - first) 0
      (nonzero 0 ⟨by decide, by decide⟩)
  have lastPair := Components.Nonzero.ofLine_coordinatePair_ne_zero
    (gaussianConstant factor * coordinatePositivePower exponent) first (last - first) 1
      (nonzero 1 ⟨by decide, by decide⟩)
  exact Dense.Rational.CauchyIndex.Bounds.cauchyIndex2_bounds_of_counts
    (Components.pathReal (gaussianConstant factor * coordinatePositivePower exponent) first (last - first))
    (Components.pathImag (gaussianConstant factor * coordinatePositivePower exponent) first (last - first))
    0 1 (exponent + 1) counts.1 counts.2 firstPair lastPair

/-- A nonzero constant times the actual mth coordinate-power chord has raw index between minus two-m and two-m.

The scalar predecessor identity changes only the stated numerical bound.
The original left product, endpoints, clock and chord floor remain fixed.
-/
theorem segment_constant_power_doubledWinding_bounds (factor : Canonical) (factorNonzero : factor ≠ 0)
    (power : Nat) (powerPositive : 0 < power) (first last : Canonical)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (Affine.line first (last - first) time)) :
    -((2 * power : Nat) : Int) ≤
        (Segment.segment (gaussianConstant factor * coordinatePositivePower (power - 1)) first last).doubledWinding ∧
      (Segment.segment (gaussianConstant factor * coordinatePositivePower (power - 1)) first last).doubledWinding ≤
        ((2 * power : Nat) : Int) := by
  have degreeRead : power - 1 + 1 = power := by omega0
  have original := segment_constant_doubledWinding_bounds factor factorNonzero
    first last floor positive lower (power - 1)
  exact Eq.mp (congrArg (fun degree : Nat =>
    -((2 * degree : Nat) : Int) ≤
        (Segment.segment (gaussianConstant factor * coordinatePositivePower (power - 1)) first last).doubledWinding ∧
      (Segment.segment (gaussianConstant factor * coordinatePositivePower (power - 1)) first last).doubledWinding ≤
        ((2 * degree : Nat) : Int)) degreeRead) original

end Purelib.Polynomial.Winding.Polygon.Power

end
