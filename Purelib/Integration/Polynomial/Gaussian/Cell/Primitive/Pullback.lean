module

public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Approximation.Gaussian.Segment.Comparison
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Polynomial primitive comparisons through original nonlinear coordinates

The coordinate's actual first-order remainder and displacement bounds
control the composition of a retained polynomial primitive. A whole-cell
coefficient comparison then bounds its endpoint increment against the
same original integration cell, using finite midpoint refinement.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Bounds
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {coefficient : CoefficientPolynomial} {box : Box}

/-- Compose the original polynomial primitive with a coordinate having genuine first-order remainder control.

The coordinate and tangent remain the supplied functions. The displayed
bound is derived from their original quantitative laws and the retained
polynomial primitive, without constructing another coordinate or primitive.
-/
theorem pullback_increment_bound (primitive : DensePrimitive coefficient box)
    (coordinate tangent : Rational → Canonical)
    (inside : ∀ parameter, unitInterval.Contains parameter → box.Contains (coordinate parameter))
    (displacementBound remainderBound : Rational) (remainderNonnegative : 0 ≤ remainderBound)
    (displacement : ∀ {x y}, unitInterval.Contains x → unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y) ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ {x y}, unitInterval.Contains x → unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y - tangent y * (⟨x - y, 0⟩ : Canonical)) ≤
        remainderBound * (x - y) ^ 4)
    {x y : Rational} (xInside : unitInterval.Contains x) (yInside : unitInterval.Contains y) :
    Norm.Basic.normSq (primitive.value.eval (coordinate x) - primitive.value.eval (coordinate y) -
        (coefficient.eval (coordinate y) * tangent y) * (⟨x - y, 0⟩ : Canonical)) ≤
      2 * (primitive.remainderBound * displacementBound ^ 2 +
        Box.denseEvalNormBound coefficient box * remainderBound) * (x - y) ^ 4 := by
  let firstError := primitive.value.eval (coordinate x) - primitive.value.eval (coordinate y) -
    coefficient.eval (coordinate y) * (coordinate x - coordinate y)
  let secondError := coefficient.eval (coordinate y) *
    (coordinate x - coordinate y - tangent y * (⟨x - y, 0⟩ : Canonical))
  have distance := Arithmetic.pow_le_pow_direct
    (Norm.Basic.normSq_nonneg (coordinate x - coordinate y)) (displacement xInside yInside) 2
  have distanceSquared : Norm.Basic.normSq (coordinate x - coordinate y) ^ 2 ≤
      displacementBound ^ 2 * (x - y) ^ 4 := distance.trans_eq (by ring1)
  have firstBound : Norm.Basic.normSq firstError ≤
      primitive.remainderBound * displacementBound ^ 2 * (x - y) ^ 4 :=
    (primitive.increment_bound (inside y yInside) (inside x xInside)).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct distanceSquared
        primitive.remainderBound_nonnegative).trans_eq (by ring1))
  have secondBound : Norm.Basic.normSq secondError ≤
      (Box.denseEvalNormBound coefficient box * remainderBound) * (x - y) ^ 4 := by
    rewrite [Norm.Basic.normSq_mul]
    calc
      _ ≤ Norm.Basic.normSq (coefficient.eval (coordinate y)) *
          (remainderBound * (x - y) ^ 4) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct (remainder xInside yInside)
          (Norm.Basic.normSq_nonneg _)
      _ ≤ Box.denseEvalNormBound coefficient box *
          (remainderBound * (x - y) ^ 4) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Box.normSq_eval_le_denseEvalNormBound coefficient (inside y yInside))
          (Arithmetic.mul_nonneg_direct remainderNonnegative
            (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct (x - y)) 2
              |>.trans_eq (by ring1)))
      _ = _ := by ring1
  have identity : primitive.value.eval (coordinate x) - primitive.value.eval (coordinate y) -
      (coefficient.eval (coordinate y) * tangent y) * (⟨x - y, 0⟩ : Canonical) = firstError + secondError := by
    dsimp only [firstError, secondError]
    ring1
  rewrite [identity]
  calc
    _ ≤ 2 * (Norm.Basic.normSq firstError + Norm.Basic.normSq secondError) :=
      Norm.Bounds.normSq_add_le_two _ _
    _ ≤ 2 * (primitive.remainderBound * displacementBound ^ 2 * (x - y) ^ 4 +
        (Box.denseEvalNormBound coefficient box * remainderBound) * (x - y) ^ 4) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstBound secondBound) (by decide)
    _ = _ := by ring1

/-- A whole-cell coefficient error through the actual coordinate bounds the same original cell integral.

The source coefficient includes the supplied tangent exactly once. The
coordinate's second-order remainder is proved separately on the original
domain; finite subdivision removes it from this final increment estimate.
-/
theorem pullback_integral_error_le (cell : Basic.CellModel) (primitive : DensePrimitive coefficient box)
    (coordinate tangent : Rational → Canonical)
    (inside : ∀ parameter, unitInterval.Contains parameter → box.Contains (coordinate parameter))
    (displacementBound remainderBound bound : Rational) (remainderNonnegative : 0 ≤ remainderBound)
    (displacement : ∀ {x y}, unitInterval.Contains x → unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y) ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ {x y}, unitInterval.Contains x → unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y - tangent y * (⟨x - y, 0⟩ : Canonical)) ≤
        remainderBound * (x - y) ^ 4)
    (uniform : ∀ parameter, unitInterval.Contains parameter →
      Norm.Basic.normSq (coefficient.eval (coordinate parameter) * tangent parameter -
        (displacedPolynomial cell).eval (⟨parameter, 0⟩ : Canonical)) ≤ bound) :
    Norm.Basic.normSq (primitive.value.eval (coordinate 1) - primitive.value.eval (coordinate 0) -
      cell.integralSample) ≤ 2 * bound := by
  let right := DensePrimitive.ofPolynomial (displacedPolynomial cell) unitBox
  let composedRemainder := 2 * (primitive.remainderBound * displacementBound ^ 2 +
    Box.denseEvalNormBound coefficient box * remainderBound)
  have composedNonnegative : 0 ≤ composedRemainder := by
    apply Arithmetic.mul_nonneg_direct (by decide)
    have first := Arithmetic.mul_nonneg_direct primitive.remainderBound_nonnegative
      (Arithmetic.sq_nonneg_direct displacementBound)
    have second := Arithmetic.mul_nonneg_direct
      (Box.denseHornerNormBounds_nonneg coefficient box).1 remainderNonnegative
    exact Arithmetic.add_le_add_direct first second
  have rightTaylor {x y : Rational} (xInside : unitInterval.Contains x) (yInside : unitInterval.Contains y) :
      Norm.Basic.normSq (right.value.eval (⟨x, 0⟩ : Canonical) - right.value.eval (⟨y, 0⟩ : Canonical) -
        (displacedPolynomial cell).eval (⟨y, 0⟩ : Canonical) * (⟨x - y, 0⟩ : Canonical)) ≤
          right.remainderBound * (x - y) ^ 4 := by
    have original := right.increment_bound (unitLine_inside yInside) (unitLine_inside xInside)
    have line (parameter : Rational) : Purelib.Geometry.Rational.Affine.line 0 1 parameter =
        (⟨parameter, 0⟩ : Canonical) := by
      change (0 : Canonical) + (⟨parameter, 0⟩ : Canonical) * 1 = _
      rewrite [Basic.mul_one, Basic.zero_add]
      rfl
    rewrite [line, line] at original
    have movement : (⟨x, 0⟩ : Canonical) - (⟨y, 0⟩ : Canonical) = (⟨x - y, 0⟩ : Canonical) := by
      apply Basic.ext
      · rfl
      · change (0 : Rational) - 0 = 0
        ring1
    rewrite [movement] at original
    have norm : Norm.Basic.normSq (⟨x - y, 0⟩ : Canonical) ^ 2 = (x - y) ^ 4 := by
      change ((x - y) ^ 2 + (0 : Rational) ^ 2) ^ 2 = _
      ring1
    rewrite [norm] at original
    exact original
  have estimate := Purelib.Approximation.Gaussian.Segment.Comparison.difference_increment_le
    (fun parameter => primitive.value.eval (coordinate parameter))
    (fun parameter => right.value.eval (⟨parameter, 0⟩ : Canonical))
    (fun parameter => coefficient.eval (coordinate parameter) * tangent parameter)
    (fun parameter => (displacedPolynomial cell).eval (⟨parameter, 0⟩ : Canonical))
    unitInterval composedRemainder right.remainderBound bound composedNonnegative right.remainderBound_nonnegative
    (fun firstInside lastInside => pullback_increment_bound primitive coordinate tangent inside displacementBound
      remainderBound remainderNonnegative displacement remainder firstInside lastInside)
    rightTaylor uniform (first := 1) (last := 0) ⟨by decide, le_rfl⟩ ⟨le_rfl, by decide⟩
  change Norm.Basic.normSq (_ - (right.value.eval 1 - right.value.eval 0)) ≤ _ at estimate
  rewrite [displacedPrimitive_increment, show (1 - 0 : Rational) ^ 2 = 1 by decide,
    Fraction.Field.mul_one_direct] at estimate
  exact estimate

end Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
