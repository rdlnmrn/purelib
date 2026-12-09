module

public import Purelib.Polynomial.Power.Gaussian.Jet
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Algebra.Power.Gaussian.Signed.Secant
import Purelib.Calculus.Secant.Gaussian.Arithmetic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite first-order error of an inverse power on an annulus -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Box

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.Power.Gaussian
open Purelib.Polynomial
open Purelib.Calculus.Secant.Gaussian.Arithmetic (reciprocal_remainder)

/-- A positive lower quadrance and the box folds bound the inverse-power remainder uniformly. -/
public def inversePowerRemainderBound (degree : Nat.Positive.RootDegree) (box : Box) (margin : Rational) :
    Rational :=
  let polynomial := Power.Gaussian.rootPolynomial 0 degree
  let inverse := (margin ^ degree.value)⁻¹
  2 * (denseLipschitzBound polynomial box ^ 2 * inverse ^ 3 +
    Taylor.denseTaylorRemainderBound polynomial box * inverse ^ 2)

/-- The diagonal retains the original negative power's derivative in its scalar form. -/
private theorem inversePowerSlope (point : Canonical) (degree : Nat.Positive.RootDegree) (nonzero : point ≠ 0) :
    -(((degree.value : Canonical) * point ^ (degree.value - 1)) *
      ((point ^ degree.value)⁻¹ * (point ^ degree.value)⁻¹)) =
      -(degree.value : Canonical) * (point ^ (degree.value + 1))⁻¹ := by
  let before := degree.value - 1
  have degreeRead : before + 1 = degree.value := Nat.sub_add_cancel degree.positive
  have lowerRead : before + 1 - 1 = before := Nat.add_sub_cancel before 1
  have cast (factor : Nat) (value : Canonical) :
      Gaussian.Scale.scale (factor : Rational) value = (factor : Canonical) * value := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im, Gaussian.Cast.natCast_re, Gaussian.Cast.natCast_im] <;> ring1
  have negativeCast (factor : Nat) (value : Canonical) :
      Gaussian.Scale.scale (-(factor : Rational)) value = -(factor : Canonical) * value := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im, Gaussian.Cast.natCast_re,
        Gaussian.Cast.natCast_im] <;> ring1
  have diagonal := Signed.Secant.signedPowerKernel_diagonal point nonzero (.negative before)
  simp only [Signed.Secant.signedPowerKernel, Signed.Secant.signedPowerDerivative,
    Secant.powerKernel_diagonal, Secant.powerDerivative, negativeCast] at diagonal
  rw [← Nat.cast_succ before, cast] at diagonal
  rw [← degreeRead, lowerRead]
  exact diagonal

/-- Bound an original inverse-power chord by the uniform quadratic Taylor remainder.

Both parameter samples stay in the supplied box and retain the same
positive quadrance floor. The displayed derivative is taken at the
second supplied sample. No separation of the two samples is required.
-/
public theorem normSq_inversePower_remainder_le
    (degree : Nat.Positive.RootDegree) (box : Box) {margin : Rational} (marginPositive : 0 < margin)
    {first last : Canonical} (firstInside : box.Contains first) (lastInside : box.Contains last)
    (firstLower : margin ≤ normSq first) (lastLower : margin ≤ normSq last) :
    let tangent := -(degree.value : Canonical) * (last ^ (degree.value + 1))⁻¹
    normSq ((first ^ degree.value)⁻¹ - (last ^ degree.value)⁻¹ - tangent * (first - last)) ≤
      inversePowerRemainderBound degree box margin * normSq (first - last) ^ 2 := by
  intro tangent
  let polynomial := Power.Gaussian.rootPolynomial 0 degree
  let inverse : Rational := (margin ^ degree.value)⁻¹
  let upper := first ^ degree.value
  let lower := last ^ degree.value
  let displacement := first - last
  let slope := (degree.value : Canonical) * last ^ (degree.value - 1)
  let reciprocalSquare := lower⁻¹ * lower⁻¹
  let powerError := upper - lower - slope * displacement
  let lip := denseLipschitzBound polynomial box
  let taylor := Taylor.denseTaylorRemainderBound polynomial box
  have nonzero (point : Canonical) (lower : margin ≤ normSq point) : point ≠ 0 := by
    intro equal
    exact (marginPositive.trans_le lower).ne' (Gaussian.Norm.Basic.normSq_eq_zero.mpr equal)
  have upperNonzero := Gaussian.Power.pow_ne_zero_direct first (nonzero first firstLower) degree.value
  have lowerNonzero := Gaussian.Power.pow_ne_zero_direct last (nonzero last lastLower) degree.value
  have inverseBound (point : Canonical) (paid : margin ≤ normSq point) :
      normSq ((point ^ degree.value)⁻¹) ≤ inverse := by
    rw [Gaussian.Field.inv_eq,
      Gaussian.Field.normSq_inv _ (Gaussian.Power.pow_ne_zero_direct point (nonzero point paid) degree.value),
      Gaussian.Power.normSq_pow]
    exact Rat.Fraction.Order.Field.inv_le_inv_of_pos_direct
      (pow_pos_direct marginPositive degree.value) (pow_le_pow_direct marginPositive.le paid degree.value)
  have inverseNonneg : 0 ≤ inverse :=
    (normSq_nonneg lower⁻¹).trans (inverseBound last lastLower)
  have squareBound : normSq reciprocalSquare ≤ inverse ^ 2 :=
    (normSq_mul _ _).trans_le ((mul_le_mul_direct (inverseBound last lastLower) (inverseBound last lastLower)
      (normSq_nonneg _) inverseNonneg).trans_eq (by ring1))
  have productBound : normSq (upper⁻¹ * reciprocalSquare) ≤ inverse ^ 3 :=
    (normSq_mul _ _).trans_le ((mul_le_mul_direct (inverseBound first firstLower) squareBound
      (normSq_nonneg _) inverseNonneg).trans_eq (by ring1))
  have slopeRead : -(slope * reciprocalSquare) = tangent :=
    inversePowerSlope last degree (nonzero last lastLower)
  have split :
      upper⁻¹ - lower⁻¹ - tangent * displacement =
        ((upper - lower) * (upper - lower)) * (upper⁻¹ * reciprocalSquare) -
          powerError * reciprocalSquare := by
    calc
      _ = (upper⁻¹ - lower⁻¹ + (upper - lower) * reciprocalSquare) - powerError * reciprocalSquare := by
        rw [← slopeRead]
        dsimp only [powerError]
        ring1
      _ = _ := by
        rw [show upper⁻¹ - lower⁻¹ + (upper - lower) * reciprocalSquare =
          (upper - lower) * (upper - lower) * upper⁻¹ * reciprocalSquare from
          reciprocal_remainder upper lower upperNonzero lowerNonzero]
        ring1
  have power := normSq_eval_sub_eval_le_denseLipschitzBound polynomial firstInside lastInside
  have remainder := Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound
    polynomial firstInside lastInside
  dsimp only [polynomial] at power remainder
  rw [Power.Gaussian.rootPolynomial_eval, Power.Gaussian.rootPolynomial_eval,
    Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at power remainder
  rw [Power.Gaussian.derivative_eval] at remainder
  have powerSquare : normSq ((upper - lower) * (upper - lower)) ≤ lip ^ 2 * normSq displacement ^ 2 := by
    have squared := pow_le_pow_direct (normSq_nonneg (upper - lower)) power 2
    rw [normSq_mul]
    exact (show normSq (upper - lower) * normSq (upper - lower) = normSq (upper - lower) ^ 2 by ring1).trans_le
      (squared.trans_eq (by change (lip * normSq displacement) ^ 2 = _; ring1))
  have part1 :
      normSq (((upper - lower) * (upper - lower)) * (upper⁻¹ * reciprocalSquare)) ≤
        lip ^ 2 * normSq displacement ^ 2 * inverse ^ 3 :=
    (normSq_mul _ _).trans_le (mul_le_mul_direct powerSquare productBound (normSq_nonneg _)
      ((normSq_nonneg _).trans powerSquare))
  have part2 : normSq (powerError * reciprocalSquare) ≤ taylor * normSq displacement ^ 2 * inverse ^ 2 :=
    (normSq_mul _ _).trans_le (mul_le_mul_direct remainder squareBound (normSq_nonneg _)
      ((normSq_nonneg _).trans remainder))
  change normSq (upper⁻¹ - lower⁻¹ - tangent * displacement) ≤ _
  rw [split]
  exact (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct part1 part2) (by decide)).trans_eq (by
      change 2 * (lip ^ 2 * normSq displacement ^ 2 * inverse ^ 3 +
          taylor * normSq displacement ^ 2 * inverse ^ 2) =
        2 * (lip ^ 2 * inverse ^ 3 + taylor * inverse ^ 2) * normSq displacement ^ 2
      ring1))

/-- The affine chord retains both endpoint observation errors and the inverse-power Taylor error.

The first affine point corresponds to the first parameter and the second
to the derivative's original base sample. Both readings keep their own
error bounds at these same finite observations.
-/
public theorem normSq_inversePower_chord_le
    (degree : Nat.Positive.RootDegree) (box : Box) {margin : Rational} (marginPositive : 0 < margin)
    {first last firstPoint lastPoint : Canonical} (firstInside : box.Contains first) (lastInside : box.Contains last)
    (firstLower : margin ≤ normSq first) (lastLower : margin ≤ normSq last)
    {firstError lastError : Rational}
    (firstRead : normSq ((first ^ degree.value)⁻¹ - firstPoint) ≤ firstError)
    (lastRead : normSq ((last ^ degree.value)⁻¹ - lastPoint) ≤ lastError) :
    let tangent := -(degree.value : Canonical) * (last ^ (degree.value + 1))⁻¹
    normSq (firstPoint - lastPoint - tangent * (first - last)) ≤
      2 * (2 * (firstError + lastError) +
        inversePowerRemainderBound degree box margin * normSq (first - last) ^ 2) := by
  intro tangent
  let firstImage := (first ^ degree.value)⁻¹
  let lastImage := (last ^ degree.value)⁻¹
  let observation := (firstPoint - firstImage) + (lastImage - lastPoint)
  let remainder := firstImage - lastImage - tangent * (first - last)
  have firstGap := (Gaussian.Norm.Bounds.normSq_sub_symm firstPoint firstImage).trans_le firstRead
  have observed := (Gaussian.Norm.Bounds.normSq_add_le_two (firstPoint - firstImage) (lastImage - lastPoint)).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct firstGap lastRead) (by decide))
  have approximation := normSq_inversePower_remainder_le degree box marginPositive
    firstInside lastInside firstLower lastLower
  have split (a b c d linear : Canonical) : a - b - linear = ((a - c) + (d - b)) + (c - d - linear) := by
    ring1
  have chord := split firstPoint lastPoint firstImage lastImage (tangent * (first - last))
  exact (congrArg normSq chord).trans_le
    ((Gaussian.Norm.Bounds.normSq_add_le_two observation remainder).trans
      (mul_le_mul_of_nonneg_left_direct (add_le_add_direct observed approximation) (by decide)))

end Purelib.Polynomial.Dense.Gaussian.Bounds.Box
