module

public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Coefficient variation from both orientations of a retained primitive increment -/

namespace Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {polynomial : CoefficientPolynomial} {box : Box}

/-- The two retained increment remainders bound variation of the primitive's actual coefficient.

The original forward and reverse affine errors add to the coefficient
difference multiplied by the same displacement. Cancelling positive
displacement quadrance gives the bound, and a stationary displacement
has zero coefficient variation.
-/
public theorem coefficient_variation_le (primitive : DensePrimitive polynomial box)
    {first last : Canonical} (firstInside : box.Contains first) (lastInside : box.Contains last) :
    normSq (polynomial.eval last - polynomial.eval first) ≤
      4 * primitive.remainderBound * normSq (last - first) := by
  let displacement := last - first
  let variation := polynomial.eval last - polynomial.eval first
  let forward := primitive.value.eval last - primitive.value.eval first - polynomial.eval first * displacement
  let reverse := primitive.value.eval first - primitive.value.eval last - polynomial.eval last * (first - last)
  by_cases stationary : last = first
  · have value : normSq variation = 0 :=
      (congrArg (fun current => normSq (polynomial.eval current - polynomial.eval first)) stationary).trans
        ((congrArg normSq (Gaussian.Basic.sub_self _)).trans Gaussian.Norm.Basic.normSq_zero)
    exact value.trans_le (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) primitive.remainderBound_nonnegative)
      (Gaussian.Norm.Basic.normSq_nonneg _))
  · have nonzero : displacement ≠ 0 := fun zero => stationary (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero)
    have distance := Gaussian.Norm.Basic.normSq_pos nonzero
    have reverseDistance : normSq (first - last) = normSq displacement :=
      (congrArg normSq (show first - last = -displacement by dsimp [displacement]; ring1)).trans
        (Gaussian.Norm.Basic.normSq_neg _)
    have firstBound : normSq forward ≤ primitive.remainderBound * normSq displacement ^ 2 :=
      primitive.increment_bound firstInside lastInside
    have lastBound : normSq reverse ≤ primitive.remainderBound * normSq displacement ^ 2 :=
      (primitive.increment_bound lastInside firstInside).trans_eq
        (congrArg (fun read => primitive.remainderBound * read ^ 2) reverseDistance)
    have sum : forward + reverse = variation * displacement := by
      dsimp only [forward, reverse, variation, displacement]
      ring1
    have product : normSq variation * normSq displacement ≤
        (4 * primitive.remainderBound * normSq displacement) * normSq displacement :=
      calc
        _ = normSq (forward + reverse) :=
          (Gaussian.Norm.Basic.normSq_mul _ _).symm.trans (congrArg normSq sum.symm)
        _ ≤ 2 * (normSq forward + normSq reverse) := Gaussian.Norm.Bounds.normSq_add_le_two _ _
        _ ≤ _ := (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct firstBound lastBound) (by decide)).trans_eq (by ring1)
    exact Arithmetic.le_of_mul_le_mul_right_direct product distance

end Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
